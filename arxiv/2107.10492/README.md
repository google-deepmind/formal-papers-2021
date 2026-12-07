# Bandit Quickest Changepoint Detection (`arXiv:2107.10492v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of the mathematical definitions, lemmas, theorems, and linear Gaussian sensing instantiations from *Bandit Quickest Changepoint Detection* (`arXiv:2107.10492v3`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bandit Quickest Changepoint Detection*
- **Author(s)**: Aditya Gopalan, Venkatesh Saligrama, Braghadeesh Lakshminarayanan
- **Copyright**: Copyright © 2021 Aditya Gopalan, Venkatesh Saligrama, Braghadeesh Lakshminarayanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10492 (`arXiv:2107.10492v3`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration lives inside `namespace Papers.arxiv_2107_10492` with zero `sorry`s, zero paper-specific axioms, and zero unproved hypotheses.
- Empirical numerical simulation experiments and plots (Section 6, Appendices C–D, Figures 2–18) are non-theorem experimental evaluations and are outside formal theorem scope; the conceptual spatial location-subset probing model depicted in Figure 1 is formalized in `Papers/arxiv_2107_10492/GaussianSensing.lean`.
- Two mathematical discrepancies identified in `arXiv:2107.10492v3` (the threshold of Lemma 2 near $x = 1/10$, and the incomplete-support exploration condition in Theorem 3) together with an Assumption 3 domain clarification are documented with compiling Lean counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2107_10492.lean`](Papers/arxiv_2107_10492/): top-level umbrella re-exporting all 12 modules below.
- [`Defs.lean`](Papers/arxiv_2107_10492/Defs.lean): parametric observation laws `Pobs`, marginal KL `marginalKL` / `marginalKLReal`, oracle actions `IsMostInformativeAction`, standing identifiability / bounded-KL / sub-Gaussian LLR assumptions (`IsSeparableChangeSet`, `HasBoundedMarginalKL`, `HasSubgaussianLLR`), average exploration divergence `avgExploreKL`, and parameter elimination gap `paramGap`.
- [`Trajectory.lean`](Papers/arxiv_2107_10492/Trajectory.lean): canonical trajectory sample space `TrajSpace`, history filtration `trajFiltration`, causal algorithms `BanditChangeDetector`, stopping times `stoppingTime`, excess delay `excessDelay`, trajectory laws `noChangeMeasure` and `changeMeasure`, false-alarm admissibility `IsFalseAlarmAdmissible`, causal independence, and pre-change law agreement on $\sigma(I_\eta)$.
- [`Algorithm.lean`](Papers/arxiv_2107_10492/Algorithm.lean): deterministic measurable tie-breaking `argmaxList`, $\epsilon$-Greedy Change Detector `EpsGreedyDetector` (Algorithm 1), canonical LLR constructor `mkEpsGreedyLLR`, exploration and exploitation CUSUM queues `exploreQueue` and `exploitQueue`, and the full-data MLE variant `toFullDataDetector` (Algorithm 1, full-data MLE variant, Appendix C).
- [`FalseAlarm.lean`](Papers/arxiv_2107_10492/FalseAlarm.lean): integrability, Radon–Nikodym, and unit-mean identities under `HasSubgaussianLLR`; the unit-mean exploitation likelihood-ratio martingale `exploitLRMartingale` (Lemma 3); Ville maximal bounds; and `(m, α)` false-alarm admissibility (`EpsGreedyDetector.isFalseAlarmAdmissible` and `EpsGreedyDetector.isFalseAlarmAdmissible_fullData`).
- [`StoppedDivergence.lean`](Papers/arxiv_2107_10492/StoppedDivergence.lean): domain characterization, counterexample, and repaired constant for Lemma 2 (`lemma_logineq_iff`, `lemma_logineq_counterexample`, `lemma_logineq_repaired`); direct proof of the `1 / 20` binary KL bound `binaryKLDiv_ge_one_twentieth_log_inv`; and the conditional stopped-trajectory KL divergence identity `lemma_divergence_cond` (Lemma 1).
- [`LowerBound.lean`](Papers/arxiv_2107_10492/LowerBound.lean): anytime conditional detection delay lower bound (`anytime_detection_delay_lower_bound`, Theorem 4), $\nu = 1$ lower bound (`detection_delay_lower_bound`, Theorem 2), and asymptotic low-false-alarm lower bound (`asymptotic_detection_delay_lower_bound`, Theorem 1).
- [`ExploreDrift.lean`](Papers/arxiv_2107_10492/ExploreDrift.lean): suffix partial-sum splitting (Lemma 4), sub-Gaussian Doob maximal inequalities, gap positivity `paramGap_pos` / `paramGap_pos_of_fullSupport`, and trajectory clock-rewinding `shiftTraj`.
- [`ExploreQueue.lean`](Papers/arxiv_2107_10492/ExploreQueue.lean): mutual independence, drift formulas, and centered sub-Gaussian MGF bounds for exploration increments; greedy action optimality outside `exploreBadEvent`; post-change overtaking bounds; and pre-change queue integrability `integrable_exploreQueue_noChangeMeasure`.
- [`DetectionDelay.lean`](Papers/arxiv_2107_10492/DetectionDelay.lean): coin Hoeffding (`goodCoinEvent`), exploitation Chernoff (`badExploitEvent`), a.s. finiteness and integrability of excess delay, and non-asymptotic Theorem 3 detection delay bounds (`EpsGreedyDetector.integral_excessDelay_le_sharp`, `EpsGreedyDetector.integral_excessDelay_le`, `epsGreedy_false_alarm_and_detection_delay`).
- [`QueueStability.lean`](Papers/arxiv_2107_10492/QueueStability.lean): explicit $O(\epsilon^{-4} \Delta_\theta^{-4})$ polynomial gap scaling `paramLearningTerm_le_polynomial`, uniform-in-$\nu$ pre-change queue stability `integral_exploreQueue_noChangeMeasure_le`, concrete window `logSqWindow`, and $\alpha \to 0^+$ asymptotic delay upper bounds `epsGreedy_limsup_delay_div_log_le`, `epsGreedy_asymptotic_delay`, and `epsGreedy_asymptotic_delay_of_fullSupport`.
- [`GaussianSensing.lean`](Papers/arxiv_2107_10492/GaussianSensing.lean): linear Gaussian observation laws `gaussianLinearObs` / `gaussianActionObs`, Kiefer–Wolfowitz design operator `kieferWolfowitzOp`, spatial location-subset probing (`subsetProbeVec`, `anomalyVec`, Figure 1), sparse coordinate sensing (`sparseGaussianObs`), exact factor-$d$ adaptivity gain `adaptive_vs_nonAdaptive_sparseGaussianObs`, and the 2D incomplete-support counterexample `epsGreedy_incompleteSupport_counterexample`.
- [`MinimaxOptimality.lean`](Papers/arxiv_2107_10492/MinimaxOptimality.lean): $\nu$-independent Theorem 3 (`epsGreedy_theorem3_uniform_of_fullSupport`), full Theorem 1 minimax sandwich (`theorem1_epsGreedy_minimax_sandwich`, `theorem1_minimax_optimality_logSqWindow`, and `*_of_fullSupport` corollaries), and the joint sparse Gaussian witness (`sparseGaussian_theorem1_and_theorem3_witness`).

## Formalization Notes

This section records two mathematical discrepancies identified in the compiled preprint Aditya Gopalan, Venkatesh Saligrama, and Braghadeesh Lakshminarayanan, *Bandit Quickest Changepoint Detection* (`arXiv:2107.10492v3`, `bqcd_arxiv.tex`)—together with formal counterexamples and sharp repairs—as well as one domain clarification for Assumption 3, all verified in Lean 4 under standard Lean axioms.

---

### 1. Threshold of Lemma 2 Near $x = 1/10$ (Appendix A, `bqcd_arxiv.tex:995–999`)

#### Compiled statement in `arXiv:2107.10492v3`
In the proof of the anytime detection delay lower bound, Lemma 2 (Appendix A, `bqcd_arxiv.tex:995–999`) states:

> For $0 < x < \frac{1}{10}$, we have $\frac{1}{2} \log \frac{1}{2x} - \log 2 \geq \frac{1}{20} \log \frac{1}{x}$.

#### Discrepancy
Rearranging logarithms shows that for every $x > 0$,
$$
\frac{1}{2} \log \frac{1}{2x} - \log 2 \geq \frac{1}{20} \log \frac{1}{x}
\iff 2^{10} x^3 \leq 1
\iff x \leq 2^{-10/3} \approx 0.09921257.
$$
Because $2^{-10/3} < \frac{1}{10}$ (since $2^{10} = 1024 > 1000 = 10^3$), the stated inequality fails on the nonempty subinterval $(2^{-10/3}, \frac{1}{10}) \subset (0, \frac{1}{10})$.

#### Formal counterexample and sharp repair (`StoppedDivergence.lean`)
- **Exact domain characterization**: `Papers.arxiv_2107_10492.lemma_logineq_iff` proves for $x > 0$ that `(1 / 20) * Real.log (1 / x) ≤ (1 / 2) * Real.log (1 / (2 * x)) - Real.log 2 ↔ x ≤ (2 : ℝ) ^ (-(10 : ℝ) / 3)`.
- **Counterexample**: `Papers.arxiv_2107_10492.lemma_logineq_counterexample` exhibits $x = 999 / 10000 \in (0, 1/10)$ where the inequality strictly reverses.
- **Sharp repaired lemma**: `Papers.arxiv_2107_10492.lemma_logineq_repaired` proves `(1 / 21) * Real.log (1 / x) ≤ (1 / 2) * Real.log (1 / (2 * x)) - Real.log 2` for all $x \in (0, 1/10]$.
- **Preservation of Theorems 1, 2, and 4 with constant $1/20$**: In `bqcd_arxiv.tex:979–982` (specifically line 980), Lemma 2 is invoked after applying the coarser lower bound $\mathrm{kl}(p \| q) \ge p \log(p/q) - \log 2$, which replaces the strictly negative second term $\frac{1}{2} \log \frac{1/2}{1 - \alpha} \in \bigl(-\frac{1}{2} \log 2,\, \frac{1}{2} \log(5/9)\bigr]$ (for $\alpha \in (0, 1/10]$) of $\mathrm{kl}(1/2 \| \alpha)$ with $-\log 2$. Using instead the tighter lower bound $\frac{1}{2} \log \frac{1/2}{1 - \alpha} \ge -\frac{1}{2} \log 2$ gives
  $$
  \mathrm{kl}(1/2 \| \alpha) \ge \frac{1}{2} \log \frac{1}{4\alpha} \ge \frac{1}{20} \log \frac{1}{\alpha}
  $$
  for all $\alpha \in (0, 1/10]$ (since $2^{20} \cdot 10^{-9} < 1$). Formalizing this directly, `Papers.arxiv_2107_10492.binaryKLDiv_ge_one_twentieth_log_inv` proves `binaryKLDiv p q ≥ (1 / 20) * Real.log (1 / α)` for all $1/2 \le p \le 1$ and $0 < q \le \alpha \le 1/10$. Consequently, the $1/20$ lower-bound constants in Theorems 1, 2, and 4 hold verbatim without modification.

---

### 2. Incomplete Exploration Support in Theorem 3 (`bqcd_arxiv.tex:628`, `1107`)

#### Compiled statement in `arXiv:2107.10492v3`
Theorem 3 Part 2 (`bqcd_arxiv.tex:622–628`) asserts the $O(\log \beta)$ expected detection delay upper bound under Assumptions 1–4 assuming only
$$
\pi(a^*_{\theta^*}) > 0,
$$
and the appendix proof (`bqcd_arxiv.tex:1107`) infers from Assumption 2 that for every $\theta \in \Theta^{(1)}$ with $a^*_\theta \neq a^*_{\theta^*}$, the parameter elimination gap
$$
\Delta_\theta := \frac{1}{2} \min\bigl(\bar{D}_{\theta^*, \theta_0},\, \bar{D}_{\theta^*, \theta}\bigr),
\qquad
\bar{D}_{\theta_1, \theta_2} := \sum_{a \in \mathcal{A}} \pi(a)\, D(\theta_1(a) \| \theta_2(a)),
$$
satisfies $0 < \Delta_\theta$.

#### Discrepancy
Assumptions 1–4 require only that for each pair of distinct parameters in $\{\theta_0\} \cup \Theta^{(1)}$ there exists *some* action $a \in \mathcal{A}$ separating them ($D(\theta(a) \| \theta'(a)) > 0$). When $\pi(a^*_{\theta^*}) > 0$ holds without full support over discriminating actions, $\pi$ can assign zero mass to every action distinguishing $\theta^*$ from a competing parameter $\theta \in \Theta^{(1)}$ satisfying $a^*_\theta \neq a^*_{\theta^*}$. In that regime:
1. $\bar{D}_{\theta^*, \theta} = 0$ and $\Delta_\theta = 0$;
2. exploration rounds cannot distinguish $\theta$ from $\theta^*$, so the competing queue $Q_t^{(1)}(\theta)$ matches $Q_t^{(1)}(\theta^*)$ indefinitely while tie-breaking can favor $\theta$; and
3. during exploitation rounds the algorithm repeatedly plays $a^*_\theta$, which may carry zero KL divergence between $\theta^*$ and $\theta_0$, yielding $\Omega(\beta)$ detection delay rather than $O(\log \beta)$.

#### Formal counterexample and sharp repair (`GaussianSensing.lean`, `DetectionDelay.lean`, `MinimaxOptimality.lean`)
- **Counterexample**: `Papers.arxiv_2107_10492.epsGreedy_incompleteSupport_counterexample` (`GaussianSensing.lean`) constructs an explicit 2-dimensional unit-variance linear Gaussian sensing model (`sparseGaussianObs 2`, $\theta_0 = (0, 0)$, $\Theta^{(1)} = \{\theta^* = (2, 0),\, \theta_{\mathrm{comp}} = (2, 3)\}$, $\pi = \delta_0$, tie-breaking list $[\theta_{\mathrm{comp}}, \theta^*]$). Here:
  - all standing Assumptions 1–4 hold (`IsSeparableChangeSet`, `HasBoundedMarginalKL` with $D_{\max} = 9/2$, `HasSubgaussianLLR` with $r = 9$);
  - $a^*_{\theta^*} = 0$, $a^*_{\theta_{\mathrm{comp}}} = 1 \neq 0$, and $\pi(a^*_{\theta^*}) = \pi(0) = 1 > 0$;
  - yet `paramGap (sparseGaussianObs 2) incompleteSupportPMF 0 incompleteSupportStar incompleteSupportComp = 0`; and
  - for every $\epsilon \in [0, 1]$ and $\beta \ge 8$, the post-change expected excess detection delay at $\nu = 1$ satisfies $\mathbb{E}^{(1, \theta^*)}[(\tau - 1)^+] \ge \beta / 8 - 1$, strictly refuting any $C_1 \log \beta + C_2$ upper bound as $\beta \to \infty$.
- **Sharp repair**: Under the exact exploration-discriminator positivity hypothesis (`∀ θ ∈ Θ₁, G.optAction θ ≠ G.optAction θStar → 0 < avgExploreKL Pobs G.π θStar θ`), `EpsGreedyDetector.integral_excessDelay_le` (`DetectionDelay.lean`) proves the complete non-asymptotic $O(\log \beta)$ bound, `QueueStability.lean` (`epsGreedy_delay_div_log_eventually_le`, `epsGreedy_limsup_delay_div_log_le`, `epsGreedy_asymptotic_delay`) proves the fixed-$\nu$ asymptotic delay bounds, and `MinimaxOptimality.lean` (`theorem1_epsGreedy_minimax_sandwich`, `theorem1_minimax_optimality_logSqWindow`) proves the full Theorem 1 minimax sandwich; together with `0 < avgExploreKL Pobs G.π θ₀ θ` this yields the $\nu$-independent bound via `integral_exploreQueue_noChangeMeasure_le`. All positivity conditions hold automatically whenever $\pi$ has full support (`∀ a : A, π a ≠ 0`), formalized in the `*_of_fullSupport` corollaries (`DetectionDelay.lean`, `QueueStability.lean`, `MinimaxOptimality.lean`).

---

### 3. Domain of Assumption 3 (`HasBoundedMarginalKL`, `bqcd_arxiv.tex:578–581`, `1115`, `1123`)

In `bqcd_arxiv.tex:578–581`, Assumption 3 states the uniform marginal KL bound $D(\theta_1(a) \| \theta_2(a)) \le D_{\max}$ for $\theta_1, \theta_2 \in \Theta^{(1)}$ and $a \in \mathcal{A}$. However, Assumption 4 ranges over all pairs in $\Theta^{(1)} \cup \{\theta_0\}$, and the appendix proof of Theorem 3 (`bqcd_arxiv.tex:1115` and `1123`) invokes the $D_{\max}$ bound for pairs involving the pre-change parameter $\theta_0$ as well. Accordingly, `Papers.arxiv_2107_10492.HasBoundedMarginalKL` (`Defs.lean`) extends the domain of Assumption 3 from $\Theta^{(1)}$ to $\Theta^{(1)} \cup \{\theta_0\}$, matching Assumption 4 and the proof at `bqcd_arxiv.tex:1115, 1123`.
