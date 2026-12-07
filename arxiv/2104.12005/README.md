# Wireless Federated Learning (WFL) for 6G Networks -- Part II: The Compute-then-Transmit NOMA Paradigm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2104.12005v1` in `namespace Papers.arxiv_2104_12005`.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source `FL_NOMA.tex` of `arXiv:2104.12005v1` (*Wireless Federated Learning (WFL) for 6G Networks -- Part II: The Compute-then-Transmit NOMA Paradigm*), along with the corresponding counterexamples and adjusted formulations formalized under standard Lean axioms in `namespace Papers.arxiv_2104_12005`.

### 1. Asymptotic SNR Feasibility Condition for Fixed $\tau$ (Section III-A, Lemma 1 & Lemma 2 Proof)

- **Source location**: `FL_NOMA.tex` (`arXiv:2104.12005v1`), Section III-A, line 145 (reformulation of `` into `` and `` *"considering a known $\tau \ge \tau_{\mathrm{low}}$"*), lines 179–189 (Lemma 1, ``), and line 213 (proof of Lemma 2: *"As mentioned previously, the optimization problem is feasible when the condition $\tau \ge \tau_{\mathrm{low}}$ is satisfied"*).
- **Note**: Under the standing physical positivity assumptions (`IsWellPosed net`, in particular $Z > 0$), the bound $\tau \ge \tau_{\mathrm{low}} = \max\{a_1, a_2\}$ is necessary for feasibility (`tauLow_le_of_primaryFeasible`, ensuring $f_n \le f_n^{\max}$ and $E_n(\tau) \ge 0$), but is not sufficient for the reduced transmission-time problem `` to admit a finite solution $t > 0$ or for the Lambert argument $b_n$ in Eq. (16) to lie in the real domain $[-e^{-1}, 0)$ of $\mathcal{W}_{-1}$. Because the Gaussian MAC rate functional satisfies
  $$\lim_{t \to +\infty} t B \log_2\!\left(1 + \frac{\sum_{i=n}^N A_i(\tau)}{t B N_0}\right) = \frac{\sum_{i=n}^N A_i(\tau)}{N_0 \ln 2},$$
  a finite feasible $t > 0$ exists if and only if $\tau \ge \tau_{\mathrm{low}}$ and the strict high-$t$ SNR threshold
  $$\sum_{i=n}^N A_i(\tau) > (N + 1 - n) Z N_0 \ln 2 \qquad \forall n \in \mathcal{N}$$
  holds (`FeasibleAt net τ`). Whenever $a_1 \le a_2$, at $\tau = \tau_{\mathrm{low}} = a_2$ at least one user exhausts its entire energy budget on local computation ($E_{n_0}(\tau_{\mathrm{low}}) = 0$), so the smallest sorted channel-energy product vanishes ($A_N(\tau_{\mathrm{low}}) = 0$) and the $n = N$ inequality in `` reduces to $Z \le 0$ for every $t > 0$; by continuity, infeasibility persists on a non-degenerate right-neighborhood of $\tau_{\mathrm{low}}$.
- **Formalized counterexamples and repair**:
  - `not_feasibleAt_tauLow_of_minCompTimeFreq_le` and `not_exists_sortedSuffixFeasible_of_not_feasibleAt` (`TimeSharing.lean`) prove that whenever `minCompTimeFreq net ≤ minCompTimeEnergy net`, no $t \in \mathbb{R}$ satisfies `SortedSuffixFeasible net (tauLow net) t`. Concrete `IsWellPosed` witnesses are given by `wflAlg1CounterexampleNet` and the 2-user heterogeneous network `wflTwoUserAlg1CounterexampleNet` (`literalAlg1_misses_minimizer_twoUser` in `Bisection.lean`, where $\tau_{\mathrm{low}} = 1$ and both $\tau = 1$ and $\tau = 9/8 > \tau_{\mathrm{low}}$ admit no feasible $t$).
  - `feasibleAt_of_sortedSuffixFeasible`, `lambertArg_mem_Ioo`, `sortedSuffixFeasible_iff_optTransmissionTime_le`, and `isMinOn_optTransmissionTime` (`TimeSharing.lean`) prove that `FeasibleAt net τ` is both necessary and sufficient for `` feasibility, places $b_n \in (-e^{-1}, 0)$, and yields Lemma 1's exact closed-form minimizer `optTransmissionTime net τ`. Moreover, Lemma 2's interval bound $\tau_{\mathrm{low}} \le \tau^* < T(\bar{\tau}) \le \tau_{\mathrm{up}}$ holds unconditionally for every feasible $\bar{\tau}$ (`lemma2_optCompTime_bounds`, `primaryOptimal_compTime_bounds` in `Bisection.lean`).

### 2. Two-Point Comparison Update and Unguarded Midpoint in Algorithm 1 (Section III-A, ``)

- **Source location**: `FL_NOMA.tex` (`arXiv:2104.12005v1`), Section III-A, Algorithm 1 (``, lines 220–239) and accompanying convergence discussion (lines 216).
- **Note**: Algorithm 1 initializes $\tau_{\mathrm{low}} = \max\{a_1, a_2\}$, $\tau_{\mathrm{m}} = \bar{\tau}$, $\tau_{\mathrm{up}} = T(\bar{\tau})$ (line 1), compares $T(\tau_{\mathrm{m}})$ only against the right-endpoint value $T(\tau_{\mathrm{up}})$ (line 7: if $T(\tau_{\mathrm{m}}) < T(\tau_{\mathrm{up}})$ set $\tau_{\mathrm{up}} := \tau_{\mathrm{m}}$, else set $\tau_{\mathrm{low}} := \tau_{\mathrm{m}}$), and updates $\tau_{\mathrm{m}} := (\tau_{\mathrm{low}} + \tau_{\mathrm{up}})/2$ (line 12).
  1. Comparing one interior evaluation $T(\tau_{\mathrm{m}})$ against one endpoint evaluation $T(\tau_{\mathrm{up}})$ does not determine which half of $[\tau_{\mathrm{low}}, \tau_{\mathrm{up}}]$ contains the unique minimizer $\tau^*$ of a strictly convex function: whenever $\tau^* \in (\tau_{\mathrm{m}}, \tau_{\mathrm{up}})$ satisfies $T(\tau_{\mathrm{m}}) < T(\tau_{\mathrm{up}})$, setting $\tau_{\mathrm{up}} := \tau_{\mathrm{m}}$ discards the half-interval $(\tau_{\mathrm{m}}, \tau_{\mathrm{up}}]$ containing $\tau^*$. In particular, at iteration 1 with $\tau_{\mathrm{m}} = \bar{\tau}$ and $\tau_{\mathrm{up}} = T(\bar{\tau})$, since $t^*(T(\bar{\tau})) > 0$ one always has $T(\tau_{\mathrm{m}}) = \tau_{\mathrm{up}} < \tau_{\mathrm{up}} + t^*(\tau_{\mathrm{up}}) = T(\tau_{\mathrm{up}})$, so iteration 1 unconditionally sets $\tau_{\mathrm{up}} := \bar{\tau}$ and permanently excludes $\tau^*$ whenever $\bar{\tau} < \tau^*$.
  2. When $a_1 \le a_2$, initializing $\tau_{\mathrm{low}} = \max\{a_1, a_2\}$ allows the midpoint $\tau_{\mathrm{m}} = (\tau_{\mathrm{low}} + \tau_{\mathrm{up}})/2$ to step into the infeasible set $\{\tau \mid \neg \mathrm{FeasibleAt}(\tau)\}$ where $t^*(\tau_{\mathrm{m}})$ is undefined as a feasible transmission time.
- **Formalized counterexamples and repair**:
  - `literalAlg1_misses_minimizer_quad`, `literalAlg1_misses_minimizer_wfl`, and the 2-user heterogeneous NOMA counterexample `literalAlg1_misses_minimizer_twoUser` (`Bisection.lean`) formalize the literal update (`literalAlg1Init`, `literalAlg1Step`, `literalAlg1Iter`) and prove on well-posed `WflNetwork` instances with feasible initializer $\bar{\tau} = 5/4$ that $\frac{5}{4} < \tau^* < T(\frac{5}{4}) = \frac{9}{4}$, iteration 1 moves $\tau_{\mathrm{m}}$ to $\frac{9}{8}$ with `¬ FeasibleAt net (9 / 8)`, and for all $k \ge 1$ the bracket $[\tau_{\mathrm{low}, k}, \tau_{\mathrm{up}, k}] \subseteq [1, 5/4]$ permanently excludes $\tau^*$ with $|\tau_{\mathrm{up}, k} - \tau^*| \ge \tau^* - \frac{5}{4} > 0$.
  - Using strict unimodality of $T(\tau)$ (`isStrictUnimodalMinOn_totalDelay`, derived from `strictConvexOn_totalDelay`) on $[\tau_{\min}, T(\bar{\tau})]$ for any feasible lower bracket $\tau_{\min} \le \tau^*$ (canonically `feasibleLowerBracket net τBar`), `repairedDelayBracket` and `repairedDelayApprox` (`Bisection.lean`) apply golden-section search (`Optimization.goldenSectionIter`) while keeping all iterates inside `{τ | FeasibleAt net τ}` (`feasibleAt_repairedDelayBracket`), achieving accuracy $\epsilon$ in $\mathcal{O}(N \log_2((\tau_{\mathrm{up}} - \tau_{\min})/\epsilon))$ closed-form Lambert-branch evaluations (`repairedDelayApprox_converges_in_goldenSearchSteps`, `repairedDelaySolver_complexity_bound`).

### 3. Omitted $-1$ Term in Intermediate Rate-to-SINR Inequality (Section III-B, Eq. (23))

- **Source location**: `FL_NOMA.tex` (`arXiv:2104.12005v1`), Section III-B, unnumbered display equation (Eq. (23)) at line 275.
- **Note**: Rewriting constraint $\mathrm{C}_2$ of ``,
  $$Z \le t B \log_2\!\left(1 + \frac{E_n g_n}{\sum_{i=n+1}^N E_i g_i + t B N_0}\right),$$
  line 275 displays
  $$2^{\frac{Z}{tB}} \le \frac{E_n g_n}{\sum_{i=n+1}^N E_i g_i + t B N_0}, \qquad \forall n \in \mathcal{N},$$
  omitting $-1$ on the left-hand side. The subsequent logarithmic reformulation at lines 280 and 292 (``) restores the $-1$ term inside $\ln(2^{\frac{Z}{B}\exp(-\tilde{t})} - 1)$.
- **Formalized counterexample and repair**:
  - `not_literalEq23_of_sortedFdoFeasible_sampleTwoUserNetwork` (`FixedDecodingOrder.lean`) exhibits the explicit feasible allocation $(\tau, t, E) = (2, 1, [7/4, 4])$ on the well-posed 2-user network `sampleTwoUserNetwork`, satisfying `SortedFdoFeasible` ($1 \le \log_2(12/5)$ at user $0$ and $1 \le \log_2(5)$ at user $1$) while giving a counterexample to `literalEq23RateBound` at user $0$ ($2^1 = 2 \not\le 7/5$).
  - `repairedEq23RateBound_iff_le_sortedFdoRate` (`FixedDecodingOrder.lean`) proves the exact equivalence between $2^{Z/(tB)} - 1 \le \mathrm{SINR}_n$ (`repairedEq23RateBound`) and $Z \le \text{`sortedFdoRate`}$, from which `logFdoFeasible_iff_sortedFdoFeasible_exp`, `exists_sortedFdoFeasible_iff_exists_logFdoFeasible`, and `isMin_sortedFdo_iff_isMin_logFdo` establish exact equivalence between `` and ``.

## Source & Attribution

- **Title**: *Wireless Federated Learning (WFL) for 6G Networks -- Part II: The Compute-then-Transmit NOMA Paradigm*
- **Author(s)**: Pavlos S. Bouzinis, Panagiotis D. Diamantoulakis, George K. Karagiannidis
- **Copyright**: Copyright © 2021 Pavlos S. Bouzinis, Panagiotis D. Diamantoulakis, George K. Karagiannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12005 (`arXiv:2104.12005v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional open-conjecture or preprint hypotheses.

- **Formalized mathematical content (Sections 1–4 & Figure 1)**:
  - Local WFL computation time and energy relations, strict antitonicity and strict convexity in computation duration $\tau$, and equivalence of per-user CPU clock bounds with $\tau \ge a_1$ (Section 2.2 & Section 3, Eqs. (1)–(3), (6), and Figure 1).
  - Uplink NOMA with fixed decoding order (`FDO`, Eq. (4)) and uplink NOMA with time-sharing (`TS`) / Gaussian multiple-access channel (`MAC`) capacity region (``, Eq. (5)), including polymatroid monotonicity and submodularity, inclusion of all $N!$ `FDO` corner points, and exact time-sharing convex-combination achievability of every nonnegative rate vector in ``.
  - Joint convexity of the primary `CT-NOMA` with `TS` delay-minimization problem (``, Eq. (7)), transmit-energy saturation (``, Eqs. (8)–(11)), polymatroid reduction from $2^N - 1$ nonempty-subset constraints to $N$ suffix constraints (``–``, Eqs. (12)–(14)), and closed-form optimal transmission duration $t^*(\tau)$ via the secondary real branch $\mathcal{W}_{-1}$ of the Lambert $W$ function (Lemma 1, ``, Eqs. (15)–(18)).
  - Regularity, strict antitonicity, strict convexity, and coercivity of the reduced round-delay objective $T(\tau) = \tau + t^*(\tau)$, existence and uniqueness of the global optimal computation duration $\tau^*$, interval bounds $\tau_{\mathrm{low}} \le \tau^* < T(\bar{\tau})$ (Lemma 2, Eq. (19)), post-optimization recovery of optimal transmit energies and CPU frequencies, formal analysis and repair of the 1D search procedure in Algorithm 1 (``), and $\mathcal{O}(N \log_2((\tau_{\mathrm{up}} - \tau_{\min}) / \epsilon))$ iteration/evaluation complexity.
  - Combinatorial `CT-NOMA` with `FDO` formulation (``, Eq. (20)), canonical ascending decoding order (``–``, Eqs. (21)–(22)), exponential variable substitution and exact equivalence with the convexified program (``, Eqs. (23)–(25)), joint convexity of ``, analytical delay dominance of `CT-NOMA` with `TS` over both `CT-NOMA` with `FDO` (across all $N!$ decoding orders) and `TDMA` (Section 4), and simultaneous intended-domain non-vacuity on the heterogeneous 2-user network `sampleTwoUserNetwork`.
- **Empirical boundary (Section 4, Figures 2–3 & Table I)**: The Monte Carlo simulation plots in Figures 2–3 and numerical parameter table in Table I are empirical numerical evaluations outside mathematical theorem scope; all analytical performance-ordering and capacity-region dominance statements discussed in Section 4 are proved formally.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2104_12005.lean` | Top-level umbrella re-exporting the complete formalization |
| `Papers/arxiv_2104_12005/Defs.lean` | `WflNetwork`, `IsWellPosed`, computation/channel models, `FDO`, `MAC`/`TS`, log-`FDO`, and `TDMA` feasibility predicates, and `sampleTwoUserNetwork` |
| `Papers/arxiv_2104_12005/SystemModel.lean` | Section 2 identities, `MAC` polymatroid rank properties, `FDO` corner-point inclusion, and Carathéodory / Hahn–Banach time-sharing achievability |
| `Papers/arxiv_2104_12005/TimeSharing.lean` | Section 3.1 primary joint convexity, energy saturation, polymatroid suffix reduction, Lemma 1 Lambert $\mathcal{W}_{-1}$ solution, and sharp `FeasibleAt` characterization |
| `Papers/arxiv_2104_12005/Bisection.lean` | Section 3.1 delay strict convexity, unique global minimizer `optCompTime`, Lemma 2 interval bounds, Algorithm 1 counterexamples, and repaired golden-section solver + complexity |
| `Papers/arxiv_2104_12005/FixedDecodingOrder.lean` | Section 3.2 & Section 4 `FDO` decoding-order properties, Eq. (23) repair, log-domain equivalence and joint convexity, `TS` dominance over `FDO` and `TDMA`, and joint non-vacuity |
