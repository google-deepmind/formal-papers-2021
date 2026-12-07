# Formal Guarantees of Timely Progress for Distributed Knowledge Propagation (`arXiv:2110.12587`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Saswata Paul, Stacy Patterson, and Carlos Varela,
*Formal Guarantees of Timely Progress for Distributed Knowledge Propagation*
(`arXiv:2110.12587`, FMAS 2021, DOI `10.4204/EPTCS.348.5`), verified unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Formal Guarantees of Timely Progress for Distributed Knowledge Propagation*
- **Author(s)**: Saswata Paul, Stacy Patterson, Carlos Varela
- **Copyright**: Copyright © 2021 Saswata Paul, Stacy Patterson, Carlos Varela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12587 (`arXiv:2110.12587v1`); DOI: https://doi.org/10.4204/EPTCS.348.5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper derives a probabilistic upper bound on the worst-case time $T_S$ required for the
Two-Phase Acknowledge Protocol (TAP) to propagate knowledge $\phi$ to $R$ replicas until the
safe epistemic state $E^2 \phi$ is achieved, modeling message transmission delays via the
Multicopy Two-Hop Relay (MTR) protocol and message processing delays via an M/M/1 queueing
system. Whereas the original Athena development left several foundational steps
(`cdf-prob-conjecture`, Eq.~\ref{e17}, and Eq.~\ref{e20}) as unproved conjectures, every
mathematical result in this Lean 4 formalization is proved from first principles under standard
Lean axioms, building directly on canonical `Mathlib`, `TauCeti`, `Cslib`, and `PaperLib`
libraries.

## Module Structure

All declarations live in `namespace Papers.arxiv_2110_12587` and are exported by
`Papers/arxiv_2110_12587.lean`:

- `Papers/arxiv_2110_12587/KnowledgeAndTAP.lean`: multi-agent epistemic knowledge logic
  ($k_i \phi$, $E \phi$, $E^2 \phi$) built on `Cslib.Logics.Modal.Unary.Basic` and
  `PFunctor.linear`, together with the TAP two-phase protocol invariants, completion knowledge
  guarantee, and deterministic message count $N_M = 4 \times R$ (Section 2).
- `Papers/arxiv_2110_12587/MTRDelay.lean`: proof of `cdf-prob-conjecture` (Section 4) and the
  MTR transmission delay model $T_{D_m} = \min\{T_{sd}, T_{r_1 d}, \dots, T_{r_{M-1} d}\}$,
  closed-form CDF Eq.~\ref{e10}, derivative-equals-PDF verification, and exponential law
  $\lambda_{D_m} = \lambda_{\mathrm{MTR}} M$ (Section 3.1).
- `Papers/arxiv_2110_12587/MM1Processing.lean`: Poisson arrival counts from exponential
  interarrivals, finite-horizon and asymptotic sample-path/distributional Little's Theorem
  (Eq.~\ref{e13}–Eq.~\ref{e18}), M/M/1 detailed balance and steady-state mean occupancy
  $N_q = \lambda_a / (\mu_s - \lambda_a)$ (Eq.~\ref{e20}), mean processing delay
  $T_p = 1 / (\mu_s - \lambda_a)$ (Eq.~\ref{e21}), and exponential sojourn-time distribution
  with rate $\lambda_{P_m} = \mu_s - \lambda_a$ (Eq.~\ref{e22}) (Section 3.2).
- `Papers/arxiv_2110_12587/TimelyProgress.lean`: worst-case total time Eq.~\ref{e0}, the
  probability-bound derivation Eq.~\ref{en1}–Eq.~\ref{en6}, Erlang CDF Eq.~\ref{en7}, i.i.d.
  exponential sum laws Eq.~\ref{en8}–Eq.~\ref{en9}, the main timely progress guarantee
  Eq.~\ref{en10} (both directly and wired end-to-end from the microscopic TAP + MTR + M/M/1
  models), and asymptotic convergence of the lower bound to $1$ (Section 3.3).
- `Papers/arxiv_2110_12587/Witnesses.lean`: concrete non-degenerate witnesses inhabiting the
  epistemic Kripke model, valid completed and partial TAP executions ($R = 2$, $N_M = 8$), the
  M/M/1 benchmark at $(\lambda_a, \mu_s) = (1/2, 1)$, and the full microscopic TAP + MTR +
  M/M/1 product probability space ($R = 2$, $M = 3$, $\lambda_{\mathrm{MTR}} = 1/2$,
  $\lambda_a = 1/2$, $\mu_s = 1$).

## Formalized Results

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2110_12587` |
| :--- | :--- |
| Section 2, $E^2 \phi \implies k_i \phi \land k_i(E\phi)$ (`L476–478`) | `epistemicKnows`, `everyoneKnows`, `everyoneKnowsTwice`, `epistemic_E2_implies_knows_and_knows_E` |
| Section 2.1, TAP invariants & safety (`L483–511`) | `TAPMessageKind`, `TAPMessage`, `TAPState`, `TAPState.IsValid`, `TAPState.IsValid.safe_knowledge_of_complete` |
| Section 2.2, $N_M = 4 \times R$ (`L523–524`) | `card_tapMessage`, `TAPState.IsValid.card_exchangedMessages_of_complete` |
| Section 3, Eq.~\ref{e0} (`L554–556`) | `worstCaseProgressTime` |
| Section 3.1, Eq.~\ref{e9} (`L587–589`) | `mtrDeliveryDelay` |
| Section 3.1, Eq.~\ref{e10} (`L600–602`) | `mtrDeliveryDelay_prob_le_exp`, `mtrDeliveryDelay_prob_le_exp_of_nonneg` |
| Section 3.1, derivative = PDF & $\lambda_{D_m} = \lambda_{\mathrm{MTR}} M$ (`L604–605`) | `hasDerivAt_mtrDeliveryDelay_cdf_formula`, `hasDerivAt_cdf_mtrDeliveryDelay`, `hasLaw_mtrDeliveryDelay_expMeasure` |
| Section 3.2, Poisson arrival count (`L622`) | `mm1_arrival_count_hasLaw_poissonMeasure`, `mm1_arrival_count_prob_eq` |
| Section 3.2, Eq.~\ref{e14}–Eq.~\ref{e16} (`L636–646`) | `avgArrivalRate`, `avgProcessingDelay`, `avgProcessingDelay_eq_sum_div`, `avgQueueOccupancy` |
| Section 3.2, Eq.~\ref{e17} (`L648–650`) | `fifo_graphical_identity_of_empty_boundary`, `fifo_graphical_identity_general_boundary`, `fifo_graphical_identity_fails_when_nonempty` |
| Section 3.2, Eq.~\ref{e18} (`L652–654`) | `finite_horizon_littles_identity` |
| Section 3.2, Eq.~\ref{e13} Little's Theorem (`L628–630, 655`) | `littles_theorem_of_limits`, `littles_theorem_sample_path`, `littles_theorem_distributional` |
| Section 3.2, Eq.~\ref{e20} (`L660–662`) | `mm1QueueLengthPMF`, `mm1QueueLengthPMF_balance`, `mm1QueueLengthPMF_unique`, `mm1_mean_queue_length_hasSum`, `mm1_mean_queue_length_tsum`, `mm1_stationary_queue_length_integral` |
| Section 3.2, Eq.~\ref{e21} (`L664–666`) | `mm1_mean_sojourn_of_little_and_queue_length`, `mm1_stationary_sojourn_mean_eq` |
| Section 3.2, Eq.~\ref{e22} & M/M/1 stationarity (`L613, 668–670`) | `mm1_sojourn_rate_of_exp_and_mean`, `mm1WaitingLaw`, `mm1SojournLaw`, `mm1SojournLaw_eq_expMeasure`, `mm1_stationary_sojourn_hasLaw_expMeasure`, `mm1WaitingLaw_lindley_invariant` |
| Section 3.3, Eq.~\ref{en1}–Eq.~\ref{en6} (`L678–700`) | `totalTransmissionDelay`, `totalProcessingDelay`, `eq_en2_sum_le_of_le_and_le`, `eq_en3_prob_mono`, `eq_en4_prob_sum_le_ge_inter`, `eq_en5_prob_inter_eq_mul_of_indepFun`, `eq_en6_prob_sum_le_ge_mul` |
| Section 3.3, Eq.~\ref{en7}–Eq.~\ref{en9} (`L704–715`) | `erlangCDF`, `erlangCDF_eq_sum_of_nonneg`, `hasLaw_sum_iid_expMeasure`, `eq_en8_totalTransmissionDelay_prob_le`, `eq_en9_totalProcessingDelay_prob_le` |
| Section 3.3, Eq.~\ref{en10} (`L718–721`) | `tap_timely_progress_bound`, `tap_timely_progress_bound_of_nonneg`, `tap_timely_progress_bound_from_microscopic_model`, `tap_timely_progress_bound_of_complete_state`, `tendsto_tap_timely_progress_bound_one` |
| Section 4, `cdf-prob-conjecture` (`L789`) | `cdf_eq_prob_le` |

## Formalization Notes

- **Empty-boundary condition in Eq.~\ref{e17} (`main.tex:648–650`, `arXiv:2110.12587`)**: In the
  finite-horizon derivation of Little's Theorem (following Bertsekas and Gallager), Eq.~\ref{e17}
  writes $\frac{1}{t}\int_0^t N(\tau)\,d\tau = \frac{1}{t}\sum_{i=1}^{\alpha(t)} T(i)$ without
  explicitly stating that the system must be empty at time $t$. When messages arriving in
  $[0, t]$ remain in the system past time $t$, the integral differs from the sojourn sum by the
  remaining post-horizon sojourn `-(1 / t) * ∑ max 0 (dep i - t)`
  (`Papers.arxiv_2110_12587.fifo_graphical_identity_general_boundary`). The concrete
  two-message FIFO trace `Papers.arxiv_2110_12587.fifo_graphical_identity_fails_when_nonempty`
  (arrivals at `0` and `1/2`, departures at `2` and `3`, evaluated at `t = 1`) yields
  `3 / 2 ≠ 9 / 2`. We prove exact Eq.~\ref{e17} and Eq.~\ref{e18} under the empty-boundary
  condition (`fifo_graphical_identity_of_empty_boundary`, `finite_horizon_littles_identity`),
  and prove asymptotic Little's Theorem Eq.~\ref{e13} unconditionally without empty boundaries
  via Stidham's theorem (`littles_theorem_sample_path`) and via stationary Poisson FIFO
  expectations (`littles_theorem_distributional`).
- **Piecewise CDF domain and stability hypotheses**: In keeping with standard probability
  conventions, `erlangCDF k r t := cdf (gammaMeasure (k : ℝ) r) t` and `cdf (expMeasure r) t`
  vanish for $t \le 0$ and agree with the closed-form expressions Eq.~\ref{e10} and
  Eq.~\ref{en7} for $t \ge 0$; thus Eq.~\ref{en8}, Eq.~\ref{en9}, and Eq.~\ref{en10} hold for
  all real $x, y \in \mathbb{R}$, with explicit finite-sum specializations on $x, y \ge 0$.
  Standard positivity and stability assumptions ($R \ge 1$, $M \ge 1$, $\lambda_{\mathrm{MTR}} >
  0$, $0 \le \lambda_a < \mu_s$) are stated explicitly as theorem hypotheses.
