# arXiv:2103.12140v1 — Persistent-Idle and PI-Split Queueing Policies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled statements and derivations in `main.tex` (`arXiv:2103.12140v1`). Items 1–5 are paired with verified genuine-carrier counterexamples under all standing paper assumptions in [`ErrataCounterexamples.lean`](Papers/arxiv_2103_12140/ErrataCounterexamples.lean) and the sharp amended statements proved under standard Lean axioms; Item 6 documents the multi-server hypothesis $2 \le n$ in Lemma 3.3.

### 1. Empty-State Bound in Eq. (45) (`main.tex:782`)

- **Compiled statement**: Eq. (45) (`main.tex:782`; derived from Eq. (44) at `main.tex:776–778`) writes
  $$\mathbb{E}_\alpha[\mathcal{L}(X(\tau_0))] \le B \Big(\max_{i \in [n]} \alpha_i\Big)^2 < \infty, \qquad \alpha \in \mathcal{A}.$$
- **Note**: At an empty state $\alpha = (0, \dots, 0, l) \in \mathcal{A}$, the right-hand side vanishes ($(\max_i \alpha_i)^2 = 0$), whereas $\tau_0 \ge 1$ and a batch arrival $a(1) > s_{LI(1)}(1)$ makes $\mathcal{L}(X(\tau_0)) > 0$ with positive probability.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_empty_state_moment_bound` exhibits a 2-server instance with $\nu_A = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$ and $\nu_{S_i} = \delta_1$ ($s_{\max} = 1$, $\lambda = 1 < 2 = \mu_0 + \mu_1$) where at $\alpha = \mathrm{emptyState}\, 0$,
  $$\mathbb{E}_\alpha[\mathcal{L}(X(\tau_0))] = \frac{1}{2} > 0 = B \Big(\max_i \alpha_i\Big)^2 \qquad \forall B \in \mathbb{R},\ \gamma \in (0, 1].$$
- **Formalization**: `piExc_second_moment_le` (`LyapunovParams.lean`) and `piPathLaw_tau0_second_moment_le` (`DriftPI.lean`) use $\max(\max_i \alpha_i, 1)^2$ instead of $(\max_i \alpha_i)^2$.

### 2. Omitted $-\tau_0$ Term in Telescoping Stopping-Time Bound (`main.tex:792`)

- **Compiled statement**: Summing the drift inequality over $k \in [0, m-1]$, `main.tex:790–793` writes
  $$\mathbb{E}_\alpha[\mathcal{L}(Y_{m \wedge \sigma})] - \mathbb{E}_\alpha[\mathcal{L}(Y_0)] \le -\varepsilon\,\mathbb{E}_\alpha[\tau_{m \wedge \sigma}].$$
- **Note**: Because $Y_k = X(\tau_k)$, summing $\sum_{k=0}^{m-1} (\tau_{k+1} - \tau_k)\mathbf{1}_{\{k < \sigma\}}$ telescopes to $\tau_{m \wedge \sigma} - \tau_0$, not $\tau_{m \wedge \sigma}$. Since $\tau_0 \ge 1$, omitting $-\tau_0$ strictly sharpens the negative right-hand side when $\sigma < \infty$ (the overall theorem remains valid because $\mathbb{E}_\alpha[\tau_0] < \infty$ is additive in Eq. (50)).
- **Counterexample (`ErrataCounterexamples.lean`)**: `telescoping_tauSeq_sub_tau0_lt` proves the general strict inequality $\tau_{m \wedge \sigma} - \tau_0 < \tau_{m \wedge \sigma}$, and `erratum_telescoping_tau_sigma_drop` instantiates it on an explicit valid 2-server PI path (`IsValidPIPath 1 ω`) with $A = \{\mathrm{emptyState}\, 0\}$, $\tau_0 = 1$, $\tau_1 = 2$, and $\sigma = 1$, showing $-\varepsilon(\tau_{m \wedge \sigma} - \tau_0) \ne -\varepsilon \tau_{m \wedge \sigma}$ for all $\varepsilon > 0$.
- **Formalization**: `meanSetReturnTime_lt_top_of_sampled_drift` (`StabilityPI.lean`) carries the exact difference $\tau_{m \wedge \sigma} - \tau_0$, establishing $\mathbb{E}_\alpha[\tau_\sigma] \le \mathbb{E}_\alpha[\tau_0] + \mathbb{E}_\alpha[\mathcal{L}(X(\tau_0))]/\varepsilon < \infty$.

### 3. Variance Exponent in Eq. (65) and Eq. (86) (`main.tex:904, 1483`)

- **Compiled statement**: Both Eq. (65) (`main.tex:904`) and Eq. (86) (`main.tex:1483`) write
  $$C = \max_i \bigl(16\sigma_i + 8\sigma_i^{1/2}(\beta_i)^+\bigr)^{(1+\gamma)/2}, \qquad \sigma_i^2 := \sigma_a^2 + \sigma_{s_i}^2,\quad \beta_i := \lambda - \mu_i.$$
- **Note**: In the cited proof from Atar, Keslassy, Mendelson, Orda, and Vargaftik (*Stochastic Systems* 10(2), 2020, Lemma 6), the $L^2$ Doob maximal bound yields variance and standard-deviation terms $(16\sigma_i^2 + 8\sigma_i(\beta_i)^+)^{(1+\gamma)/2}$. The exponents on $\sigma_i$ in `main.tex:904, 1483` are halved ($16\sigma_i + 8\sigma_i^{1/2}(\beta_i)^+$), which underestimates the reflected walk moment when $\sigma_i$ is large.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_rrw_sigma_exponent` constructs a 2-server system with $\nu_A = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{2000}$, $\nu_{S_0} = \delta_1$, and $\nu_{S_1} = \delta_{2000}$ ($\lambda = 1000 < 2001 = \mu_0 + \mu_1$, $\sigma_0 = 1000$, $\beta_0 = 999$) and proves at $\gamma = 1$, $t = 1$:
  $$([\lambda - \mu_0]^+)^2 + \bigl(16\sigma_0 + 8\sigma_0^{1/2}(\beta_0)^+\bigr) < \mathbb{E}[W_1^2].$$
- **Formalization**: `ProbabilityTheory.integral_reflectedWalk_random_rpow_le` (`PaperLib.Probability.RandomWalk.ReflectedWalkMoments`) and `piExc_rrw_bound` (`LyapunovParams.lean`) prove the bound with $(16\sigma_i^2 + 8\sigma_i(\beta_i)^+)^{(1+\gamma)/2}$.

### 4. State Space $\mathcal{A}$ vs. $\mathcal{A}^S$ in Theorem 3.4 Part (iii) (`main.tex:1063`)

- **Compiled statement**: Theorem 3.4 (`main.tex:1063`) states part (iii) for any initial state $\alpha \in \mathcal{A}$ and subset $B \subset \mathcal{A}$ (where $\mathcal{A}$ is the communicating class of PI from Section 2.1).
- **Note**: Under an admissible splitting rule $f$, the communicating class $\mathcal{A}^S$ reachable from empty states under PI-Split can be strictly smaller than $\mathcal{A}$: states outside $\mathcal{A}^S$ cannot be reached from empty states under PI-Split and can be transient under $X^S$, whereas ergodic convergence to the stationary distribution $\pi_X^S$ holds on $\mathcal{A}^S$.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_piSplit_communicating_class_strict_subset` exhibits a 2-server system with $\nu_A = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$, $\nu_{S_i} = \delta_1$, and valid rule `equalSplitRule2` (splitting batches evenly when both servers are idle) for which $\alpha = ((1,0), 0) \in \mathcal{A}$ yet $\alpha \notin \mathcal{A}^S$.
- **Formalization**: `piSplitKernel` (`Model.lean`) and `piSplit_stability_theorem` (`StabilityPISplit.lean`) restrict $X^S$ to its communicating class `PIStateSplit` $= \mathcal{A}^S$.

### 5. Excursion Duration $\tau_0^S > 1$ When $|I(\alpha)| \ge 2$ (`main.tex:1069, 1071`)

- **Compiled statement**: In the proof of Theorem 3.4, `main.tex:1069, 1071` states that for $\alpha \in \mathcal{A}^* \setminus A$ with at least two idle servers different from $LI$, "the next sampling time must be after exactly 1 time slot" ($\tau_0^S = 1$), and `main.tex:1079–1089` bounds $\mathbb{E}_\alpha[\mathcal{L}(X^S(1)) - \mathcal{L}(X^S(0))]$ across a single slot.
- **Note**: When an arriving batch $a(1)$ is split across idle servers and every server receives more jobs than its slot-$1$ service capacity $s_i(1)$ (while busy servers also remain nonempty), no server becomes idle at time $1$ and $\tau_0^S > 1$ occurs with positive probability.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_piSplit_tau0_gt_one` constructs a 4-server instance with $\nu_A = \frac{1}{2}\delta_0 + \frac{1}{4}\delta_6 + \frac{1}{4}\delta_{404}$, $\nu_{S_i} = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_{101}$, and valid rule `equalSplitRule`, showing that $\alpha = ((0,0,0,100), 0) \in \mathcal{A}^S \cap \mathcal{A}^*$ has two idle servers different from $LI = 0$ and admits a positive-probability path reaching $\omega(1) \notin \Omega$ with $\tau_0^S = 2 > 1$.
- **Formalization**: `ExcursionDriftPISplit.lean`, `MomentsPISplit.lean`, and `DriftPISplit.lean` model the full multi-slot excursion `SplitExcOmega` with $1 \le \tau_0^S \le 1 + a(1)$ (`piSplitExcDelta_bounds_of_two_le`), and `exists_piDriftParams` (`LyapunovParams.lean`) chooses $\mathcal{C}$ large enough to dominate the multi-slot arrival-sum bound $n \mathbb{E}[a^2] + 2(1 + \mathbb{E}[a^2])\mathbb{E}[a^2] + \varepsilon(1 + \lambda)$.

### 6. Multi-Server Hypothesis $2 \le n$ in Lemma 3.3

- **Scope**: Lemma 3.3 (`pi_lem_drift` in `DriftPI.lean` and `piSplit_lem_drift` in `DriftPISplit.lean`) requires $2 \le n$ (`hn : 2 ≤ n`).
- **Note**: When $n = 1$, there is no server distinct from $LI(t)$, so the change event $\Omega$ (`changeSet 1`) is empty and every sampling time $\tau_k = \infty$. Consequently, the sampled-chain drift lemma does not apply to $n = 1$. Both Theorem 3.2 (`pi_stability_theorem`) and Theorem 3.4 (`piSplit_stability_theorem`) still hold for all $n \ge 1$, proved in the $n = 1$ case via a direct single-step Foster linear Lyapunov argument (`pi_stability_one` in `StabilityPI.lean` and `piSplit_stability_one` in `StabilityPISplit.lean`).

## Source & Attribution

- **Title**: *On the Persistent-Idle Load Distribution Policy Under Batch Arrivals and Random Service Capacity*
- **Author(s)**: Rami Atar, Isaac Keslassy, Gal Mendelson, Ariel Orda, Shay Vargaftik
- **Copyright**: Copyright © 2021 Rami Atar, Isaac Keslassy, Gal Mendelson, Ariel Orda, Shay Vargaftik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12140v1 (`arXiv:2103.12140v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, lemmas, propositions, theorems, and counterexamples in `Papers.arxiv_2103_12140` and its supporting `PaperLib` modules (`PaperLib.Probability.MarkovChain.SetReturnRecurrence` and `PaperLib.Probability.RandomWalk.ReflectedWalkMoments`) are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

The formalization covers all mathematical models, proofs, and main results in `main.tex` (`arXiv:2103.12140v1`, lines 1–1506 up to `\end{document}`):

- **Sections 2.1–2.2**: PI and PI-Split Markov chains on $\hat{\mathcal{A}} = \mathbb{N}^n \times [n]$, departure flow identity Eq. (5), communicating classes $\mathcal{A}$ and $\mathcal{A}^S$, irreducibility, and aperiodicity.
- **Section 3.1 (Proposition 3.1)**: Communication overhead bounds of at most one token message per batch (PI) or sub-batch (PI-Split).
- **Section 3.3 & Section 5 Appendix (Lemma 3.3; Theorem 3.2)**: Sampling times $\tau_k$, tie-breaker filtration $\mathcal{F}^\xi_t$, reflected random walk $(1+\gamma)$-moment bound Eq. (86), conditional Lyapunov drift outside finite nonempty $A \subseteq \mathcal{A}$, positive recurrence, uniqueness of the stationary distribution $\pi_X$, and convergence $\mathbb{P}_\alpha(X(t) \in B) \to \pi_X(B)$.
- **Section 3.4 (Theorem 3.4)**: Sampling-time finiteness, single-excursion distributional bridges, $\mathcal{F}^\xi_{\tau_k^S}$ drift, positive recurrence, unique stationary distribution $\pi_X^S$, and convergence $\mathbb{P}^S_\alpha(X^S(t) \in B) \to \pi_X^S(B)$ on the communicating class $\mathcal{A}^S$.

Section 4 consists of empirical simulation figures and discussion and is outside the mathematical theorem scope. Five statement discrepancies identified in the source text are documented with amended statements and compiling counterexamples in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2103_12140/ErrataCounterexamples.lean).

## Source-to-Lean Correspondence

| Compiled source item | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Sec. 2.1, Eq. (4), Eq. (5) | `piStep`, `piDeparture`, `piStep_eq_sub_piDeparture`, `piFullKernel`, `PIState`, `piKernel`, `isIrreducible_piKernel`, `isAperiodic_piKernel` | `Model.lean` |
| Sec. 2.2, Eq. (9) | `IsValidSplitRule`, `piSplitStep`, `piSplitFullKernel`, `PIStateSplit`, `piSplitKernel`, `isIrreducible_piSplitKernel`, `isAperiodic_piSplitKernel` | `Model.lean` |
| Prop. 3.1 (`main.tex:522–527`) | `pi_communication_overhead`, `pi_communication_overhead_of_empty`, `piSplit_communication_overhead`, `piSplit_rule_communication_overhead`, `piSplit_communication_overhead_of_empty` | `Communication.lean` |
| Sec. 5 Appendix, Eq. (86) (`main.tex:1464–1496`) | `ProbabilityTheory.integral_reflectedWalk_random_rpow_le`, `piExc_rrw_bound` | `ReflectedWalkMoments.lean`, `LyapunovParams.lean` |
| Lemma 3.3 (`main.tex:627–640`) | `pi_lem_drift` (`pi_drift_at_params`, `piPathLaw_single_excursion_set_drift`) | `DriftPI.lean` |
| Theorem 3.2 (`main.tex:574–579`) | `pi_stability_theorem` (`pi_stability_one`, `pi_stability_two_le`, `meanSetReturnTime_lt_top_of_sampled_drift`) | `StabilityPI.lean` |
| Theorem 3.4 (`main.tex:1059–1064`) | `piSplit_stability_theorem` (`piSplit_stability_one`, `piSplit_stability_two_le`, `piSplit_lem_drift`) | `StabilityPISplit.lean`, `DriftPISplit.lean` |

## Module Structure

- **`Model.lean`**: PI and PI-Split Markov kernels, communicating classes $\mathcal{A}$ and $\mathcal{A}^S$, departure flow identity, irreducibility, and aperiodicity.
- **`Communication.lean`**: Per-slot token accounting and Proposition 3.1.
- **`Sampling.lean`**: Path law $\mathbb{P}_\alpha$, filtrations $\mathcal{F}_t$ and $\mathcal{F}^\xi_t$, stopping times $\tau^A, \tau_k, \sigma, \tau_\sigma$, and sampled chain $Y_k$.
- **`Trajectory.lean`**: Sample-path validity, communicating-class persistence, and excursion duration bounds.
- **`Excursion.lean`**: Single-excursion model (`ExcOmega`, `excLaw`), stopped-excursion distributional bridge, Wald-type service identity, and independence of $\Delta$ from server $l_0$'s innovations.
- **`LyapunovParams.lean`**: Lyapunov function $\mathcal{L}(\alpha) = \sum_i \alpha_i^{1+\gamma}$, parameter existence (`exists_piDriftParams`), Appendix reflected random walk bound (`piExc_rrw_bound`, Eq. (86)), and one-excursion $L^2$ moment bound.
- **`ExcursionDriftPI.lean`**: Single-excursion negative drift inequality.
- **`DriftPI.lean`**: Finite target set $A = \mathcal{A} \cap B(\mathcal{C})$, multi-excursion $L^2$ bounds, strong-Markov conditional expectation lifting, and Lemma 3.3 (`pi_lem_drift`).
- **`StabilityPI.lean`**: Mean set-return time criterion from sampled-chain drift and Theorem 3.2 (`pi_stability_theorem`).
- **`TrajectoryPISplit.lean`**: PI-Split path law $\mathbb{P}^S_\alpha$, almost-sure path validity, Case A ($|I(\alpha)| \le 1$) kernel equivalence, and sampling-time finiteness.
- **`ExcursionDriftPISplit.lean`**: Case A stopped-excursion distributional identity and Case B ($|I(\alpha)| \ge 2$) multi-slot excursion representation (`SplitExcOmega`, `splitExcLaw`) with pathwise bounds.
- **`MomentsPISplit.lean`**: Finite target set $A^S$, stopped-excursion integral transfer lemmas, single-excursion and multi-excursion $L^1$/$L^2$ bounds for PI-Split.
- **`DriftPISplit.lean`**: Single-excursion negative drift and $\mathcal{F}^\xi_{\tau_k^S}$ sampled-chain drift (`piSplit_lem_drift`).
- **`StabilityPISplit.lean`**: Single-server reduction and Theorem 3.4 (`piSplit_stability_theorem`).
- **`ErrataCounterexamples.lean`**: Explicit genuine-carrier counterexamples verifying the five statement discrepancies documented in `## Formalization Notes`.
- **`PaperLib.Probability.MarkovChain.SetReturnRecurrence`** & **`PaperLib.Probability.RandomWalk.ReflectedWalkMoments`**: Reusable positive-recurrence / ergodic criterion from finite mean set-return times and reflected random walk $(1+\gamma)$-moment bounds.
