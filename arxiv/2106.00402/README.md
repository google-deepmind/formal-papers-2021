# A note on the network coloring game: A randomized distributed $(\Delta + 1)$-coloring algorithm (`arXiv:2106.00402`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Fryganiotis, Papavassiliou, and Pelekis,
*"A note on the network coloring game: A randomized distributed $(\Delta + 1)$-coloring algorithm"*
(`arXiv:2106.00402`). All results — including Theorem 1 (``), Remark 1, Remark 2,
repaired Lemma 1 (``), Lemma 2 (``), repaired Lemma 3
(``), and Theorem 2 (``) — are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
megatheorem axioms.

## Source & Attribution

- **Title**: *A note on the network coloring game: A randomized distributed $(\Delta +1)$-coloring algorithm*
- **Author(s)**: Nikolaos Fryganiotis, Symeon Papavassiliou, Christos Pelekis
- **Copyright**: Copyright © 2021 Nikolaos Fryganiotis, Symeon Papavassiliou, Christos Pelekis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00402 (`arXiv:2106.00402v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2106_00402` and are re-exported by
`Papers/arxiv_2106_00402.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2106_00402/Defs.lean` | Network coloring game (`isHappy`, `happySet`, `unhappySet`, `payoff`, `isNashEquilibrium`, `toProperColoring`), available color sets (`freeColors`, `candidateColors`, `frugalAvailColors`, `greedyAvailColors`), deterministic bounds, Markov chains (`frugalLaw`, `greedyLaw`) via `TauCeti.Probability.markovChainLaw` and `Cslib.Probability.PMF.pi`, and stopping times (`frugalTau`, `greedyTau`). |
| `Papers/arxiv_2106_00402/OneStep.lean` | Elementary inequalities (`(1 - 1/m)^m ≥ 1/4`, `(1 - 1/m)^(m - 1) ≥ e⁻¹`), finite product-PMF and two-step Markov contraction tools, sharp repairs of Lemma 1 (``), and Lemma 2 (``). |
| `Papers/arxiv_2106_00402/TailBounds.lean` | Rate parameter $\mu = -\log(1 - 1/(2^6 e^5))$ (`frugalMu`), round-1 unhappiness (`frugalLaw_round1_unhappy`), geometric decay, almost-sure finiteness, sharp repairs of Lemma 3 (``), and the dominating mixture law `frugalDomMeasure` with its excess-integral and variance bounds. |
| `Papers/arxiv_2106_00402/Coupling.lean` | Simultaneous quantile coupling (`frugalCouplingMeasure`, `randomizedCDF`, `coupledDomVar`) preserving the joint law of $(\tau_v)_{v \in V}$ while giving every coordinate marginal law `frugalDomMeasure`, plus self-contained proofs of the Lai–Robbins (1976) expectation bound and Rychlik (2008) variance bound. |
| `Papers/arxiv_2106_00402/Greedy.lean` | Greedy strategy contraction bounds, unconditional proof of Theorem 1 (``), and the triangle non-convergence counterexample for $k = \Delta + 1$ (Remark 1). |
| `Papers/arxiv_2106_00402/Main.lean` | Theorem 2 (``), expectation and almost-sure proper-coloring corollaries, public counterexamples documenting the literal boundary notes in Lemma 1, Lemma 3, and Remark 2, and non-degenerate witnesses on $K_3$. |

## Theorem Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2106_00402.*`) |
| :--- | :--- |
| Section 1.3 (lines 161–166): happiness, payoff, Nash equilibrium $\leftrightarrow$ proper $k$-coloring | `isHappy`, `payoff`, `isNashEquilibrium`, `isNashEquilibrium_iff_payoff`, `isNashEquilibrium_iff_proper`, `toProperColoring`, `isNashEquilibrium_of_coloring` |
| Remark 1 (lines 193–199): happy persistence, $|[k] \setminus \mathcal{C}_t(v)| \ge 2$ for $k \ge \Delta + 2$, and $K_3$ ($k = 3$) non-convergence | `isHappy_of_greedy_step`, `ae_greedy_happy_mono`, `two_le_card_freeColors`, `greedy_triangle_never_converges` |
| Theorem 1 (``, lines 211–221): Greedy convergence time $\mathbb{P}(\tau \le 1050 e^9 \log(n / \delta)) \ge 1 - \delta$ | `greedy_ccj_theorem`, `greedy_ccj_theorem_real`, `ae_greedyTau_ne_top` |
| Remark 2 (lines 246–252): $|\{c_t(v)\} \cup ([k] \setminus \mathcal{C}_t(v))| \ge 2$ for unhappy players under $k \ge \Delta + 1$ | `two_le_card_candidateColors_of_not_isHappy`, `two_le_card_frugalAvailColors` (boundary note: `remark2_happy_counterexample`) |
| Theorem 2 (``, lines 264–274): $\tau \le_{st} T$ with $\mathbb{E}[T] \le \frac{2}{\mu}(1 + \log n)$ and $\mathrm{Var}(T) \le \frac{4n}{\mu^2}$ | `frugal_main_theorem`, `frugal_coupledMax_bounds`, `frugal_expected_tau_le`, `frugal_reaches_proper_coloring_ae` |
| Lemma 1 (``, lines 334–339): one-step lower bound on available colors | `frugal_first_round_freeColors`, `frugal_first_round_candidateColors`, `frugal_first_round_disjunctive` (boundary note: `lemma1_literal_counterexample`, `lemma1_literal_trajectory_counterexample`) |
| Lemma 2 (``, lines 398–403): two-step happiness bound $\mathbb{P}(v \in H_{t+2} \mid v \in U_t) \ge 1/(2^6 e^5)$ | `frugal_second_round`, `frugal_two_step_happy_prob_ge`, `frugal_two_step_unhappy_contraction` |
| Lemma 3 (``, lines 490–494): stochastic domination of $\tau_v$ | `frugal_third_lemma_outside_unit_open`, `frugal_third_lemma_int`, `frugal_third_lemma_shifted`, `frugal_third_lemma_domMeasure` (boundary note: `lemma3_literal_counterexample`) |

## Formalization Notes

All substantive results of `arXiv:2106.00402` — including Theorem 1 (``), Lemma 2
(``), and Theorem 2 (``) — hold in their exact stated forms.
During formalization, we observed three minor boundary-case discrepancies in intermediate
statements (all cleanly repaired without changing any downstream theorem) and one technical step
in the coupling argument of Section 2:

1. **Lemma 1 (``, `main.tex:315,334-339`, `arXiv:2106.00402`) — available color set on happy vertices.**
   Line 309 defines $\mathcal{A}_t(v) = \{c_t(v)\} \cup ([k] \setminus \mathcal{C}_t(v))$ for
   $v \in U_t$, while line 315 sets $\mathcal{A}_t(v) = \{c_t(v)\}$ for $v \in H_t$. Because a
   vertex $v \in U_t$ may already become happy in round $t + 1$ (in which case
   $|\mathcal{A}_{t+1}(v)| = 1$ under line 315), the literal inequality
   $\mathbb{P}(|\mathcal{A}_{t+1}(v)| \ge (k - f_t(v))/5 \mid v \in U_t) \ge 1/16$ does not hold
   in full generality: on $K_2$ with $k = 17 \ge \Delta + 1$, the probability is exactly
   $1/17 < 1/16$ (formalized in `Papers.arxiv_2106_00402.lemma1_literal_counterexample` and
   `Papers.arxiv_2106_00402.lemma1_literal_trajectory_counterexample`). The paper's own proof
   actually bounds the free-color set $[k] \setminus \mathcal{C}_{t+1}(v)$ (and hence
   $\{c_{t+1}(v)\} \cup ([k] \setminus \mathcal{C}_{t+1}(v))$ and the disjunctive event
   $v \in H_{t+1} \lor |\mathcal{A}_{t+1}(v)| \ge (k - f_t(v))/5$), which we formalize in
   `frugal_first_round_freeColors`, `frugal_first_round_candidateColors`, and
   `frugal_first_round_disjunctive`. On the event $v \in H_{t+1}$, player $v$ stays happy in round
   $t + 2$ with probability $1 \ge 1/(4 e^5)$, so Lemma 2 (`frugal_second_round`) follows without
   modification.

2. **Lemma 3 (``, `main.tex:490-511`, `arXiv:2106.00402`) — real-line threshold `t ∈ (0, 1)`.**
   Under the paper's 1-indexed round convention ($\tau_v \ge 1$ a.s., with
   $\mathbb{P}(\tau_v > 1) = 1 - (1 - 1/k)^{\deg(v)}$ on line 496), every real threshold
   $t \in (0, 1)$ satisfies $\mathbb{P}(\tau_v > t) = 1 > e^{-\mu t / 2} = \mathbb{P}(2 E_\mu > t)$,
   so literal real-line stochastic dominance $\tau_v \le_{st} 2 E_\mu$ fails on $(0, 1)$
   (formalized for $K_2, k = 2, t = 1/2$ in
   `Papers.arxiv_2106_00402.lemma3_literal_counterexample`). We formalize three sharp repairs:
   - `frugal_third_lemma_outside_unit_open` / `frugal_third_lemma_int`:
     $\mathbb{P}(\tau_v > t) \le \mathbb{P}(2 E_\mu > t)$ holds for all $t \in (-\infty, 0] \cup [1, \infty)$
     (and in particular for all integers $t \in \mathbb{Z}$), using the sharp round-1 bound
     $1 - e^{-1} \le q^2$ at even integer rounds.
   - `frugal_third_lemma_shifted`: $\tau_v - 1 \le_{st} 2 E_\mu$ on all of $\mathbb{R}$.
   - `frugal_third_lemma_domMeasure`: $\tau_v \le_{st} Y$ on all of $\mathbb{R}$, where $Y$ has
     mixture law `frugalDomMeasure` $= (1 - p_0)\delta_1 + p_0(1 + 2 E_\mu)$ with
     $p_0 = (1 - e^{-1})/(1 - 1/(2^6 e^5)) \in (0, 1)$.

3. **Remark 2 (`main.tex:246-252`, `arXiv:2106.00402`) — happy vertices when $k = \Delta + 1$.**
   Line 248 states $|\{c_t(v)\} \cup ([k] \setminus \mathcal{C}_t(v))| \ge 2$ for all $v \in V$,
   which holds for every unhappy vertex (`two_le_card_candidateColors_of_not_isHappy`), while a
   happy vertex with $k = \Delta + 1$ and all $\Delta$ neighbors bearing distinct colors has
   $|\{c_t(v)\} \cup ([k] \setminus \mathcal{C}_t(v))| = 1$ (formalized for $K_2, k = 2$ in
   `Papers.arxiv_2106_00402.remark2_happy_counterexample`).

4. **Simultaneous coupling in the proof of Theorem 2 (`main.tex:524-540`, `arXiv:2106.00402`).**
   Lines 524–528 apply Strassen's coupling marginally to each vertex to obtain pairs
   $(\hat{\tau}_v, \hat{Y}_v)$ and write $\tau \sim \max_v \hat{\tau}_v$. To preserve the joint
   law of $(\tau_v)_{v \in V}$ while dominating every coordinate on a single probability space, we
   construct a simultaneous coupling on $(\mathbb{N} \to (V \to \mathrm{Fin}\,k)) \times \mathbb{R}$
   with a single auxiliary $\mathrm{Uniform}(0, 1)$ coordinate via the randomized probability
   integral transform (`randomizedCDF`) composed with the closed-form quantile (`frugalDomQuantile`)
   of `frugalDomMeasure`. Applying our self-contained proofs of the Lai–Robbins expectation bound
   (`integral_sup'_le_lai_robbins`, at $a = 1 + (2/\mu)\log n$) and Rychlik variance bound
   (`variance_sup'_le_card_mul`) yields the exact literal statement of Theorem 2
   (`frugal_main_theorem`) on the entire real line $\mathbb{R}$ (noting also the minor typographical
   sign omission $e^{\mu x}$ for $e^{-\mu x}$ in the prose on line 537, already written with the
   correct negative sign on line 540).

## Upstream Reuse

The formalization builds directly on canonical upstream libraries without duplicating standard
definitions:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.neighborFinset`, `SimpleGraph.maxDegree`,
  `SimpleGraph.Coloring`, `ProbabilityTheory.variance`, `ProbabilityTheory.HasLaw`,
  `ProbabilityTheory.expMeasure`, `MeasureTheory.MemLp`.
- **TauCeti**: `TauCeti.Probability.markovChainLaw` (and marginal/pair lemmas),
  `ProbabilityTheory.Kernel.ofPMF` (and composition), `TauCeti.Probability.expMeasure_map_const_mul`,
  `TauCeti.Probability.measureReal_Ioi_expMeasure`, `TauCeti.Probability.integral_id_expMeasure`,
  `TauCeti.Probability.integral_sq_expMeasure`, `TauCeti.Probability.integrable_pow_expMeasure`.
- **CSLib & CslibFrontier**: `Cslib.Probability.PMF.uniformOfFinset`,
  `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.pi`,
  `Cslib.Probability.StochasticallyDominates` (with `of_ae_le`, `real_Ioi_le`,
  `stochasticallyDominates_real_iff_Ioi`).
