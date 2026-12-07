# Giant Component in the Configuration Model under Geometric Constraints (`arXiv:2108.04112v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ivan Kryven and Rik Versendaal, *"Giant component in the
configuration model under geometric constraints"* (`arXiv:2108.04112v2`, 2021), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
megatheorems (with local repairs to intermediate auxiliary propositions documented in
`## Formalization Notes`, and open Conjecture 5.3 formulated as an explicit hypothesis).

## Formalization Notes

This section records local mathematical discrepancies encountered during the Lean 4 formalization
of Ivan Kryven and Rik Versendaal, *"Giant component in the configuration model under geometric
constraints"*, `arXiv:2108.04112v2` (`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`).

All headline results of the paper—including **Theorem 2.2** (`exists_giant_component`,
`tendsto_giant_component_twoStageExtinctionProb`), **Propositions 4.8, 4.9, 4.10, and 5.1**,
**Remarks 2.3, 5.2, and 5.4**, and **Appendix Theorems A.1 and A.2**—hold unconditionally and are
proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each item
below affects only an intermediate auxiliary statement or an unstated boundary side-condition, and
is accompanied in `Papers.arxiv_2108_04112` by both a formal counterexample to the literal
intermediate statement and a sharp amended theorem sufficient for all downstream proofs.

---

### 1. Proposition 3.1 (``, `Compartments_Higher_dimensions_ArXiv_15_12_2021.tex:425-439`, `arXiv:2108.04112v2`)

- **Literal statement in source**: Let $(Z_n)_n$ be a multitype branching process with multinomial
  offspring distribution, let $(S_n)_n$ be the associated inhomogeneous random walk, and let
  $S^1, S^2, \ldots, S^{|Z_n|}$ be independent copies of $S_n$. Then $Z_n$ is equal in distribution
  to $\mathcal{S}_n = \sum_{i=1}^{|Z_n|} E_{S^i}$.
- **Note**: For $n \ge 2$, distinct individuals in generation $n$ share common ancestors in
  generations $1, \dots, n - 1$, inducing positive correlation between their spatial positions even
  when $|Z_n|$ is deterministic. In particular, for binary reproduction $\nu = \delta_2$ and the 1D
  lazy random walk starting at $Z_0 = E_0$ (so $|Z_2| = 4$ deterministically), at generation $n = 2$
  we have $\mathbb{P}(Z_2 = 4 E_2) = (1/3)^6 \neq (1/9)^4 = \mathbb{P}(\mathcal{S}_2 = 4 E_2)$.
- **Formal counterexample**: `Papers.arxiv_2108_04112.exists_prop_branching_process_rw_counterexample`
  (`Papers/arxiv_2108_04112/BranchingProcess.lean`).
- **Formal repair**:
  - Exact distributional identity at $n = 1$:
    `Papers.arxiv_2108_04112.multitypeMultinomialGenPMF_one_single_eq_independentWalkHistPMF`
    (`Papers/arxiv_2108_04112/BranchingProcess.lean`).
  - Exact Many-to-One first-moment identity for all $n \ge 0$:
    `Papers.arxiv_2108_04112.tsum_multitypeMultinomialGenPMF_count_eq_mean`,
    `Papers.arxiv_2108_04112.tsum_multitypeMultinomialGenPMF_count_eq`, and
    `Papers.arxiv_2108_04112.ulamHarris_many_to_one`
    (`Papers/arxiv_2108_04112/BranchingProcess.lean`,
    `Papers/arxiv_2108_04112/UlamHarrisBranching.lean`).

---

### 2. Proposition 3.3 (``, `Compartments_Higher_dimensions_ArXiv_15_12_2021.tex:562-639`, `arXiv:2108.04112v2`)

- **Literal statement in source**: Assuming $\mathbb{P}(|Z_n| \ge M_n) > 0$, there exists
  $\delta > 0$ such that for every integer $0 \le r \le \sqrt{n}$ and $n$ large enough,
  $$\mathbb{P}\left(Z_n(k) \ge \delta \frac{M_n}{n^{d/2}} \text{ for } |k|_1 \le r \;\middle|\; |Z_n| \ge M_n\right) \ge 1 - 2(2r + 1)^d \exp\left(-\frac{\delta^2 M_n}{8 n^d}\right).$$
- **Note**: Because Proposition 3.1 fails for $n \ge 2$, early-generation displacements of the root's
  descendants shift the entire generation-$n$ population simultaneously. For $d = 1$,
  $\nu = \delta_2$, $Z_0 = E_0$, $M_n = 2^n$, and $r = 0$, the conditional event $\{Z_n(0) = 0\}$
  occurs with probability exceeding $2 \exp(-\delta^2 2^n / (8n))$ for every $\delta > 0$ and all
  sufficiently large $n$, violating the claimed bound.
- **Formal counterexample**:
  `Papers.arxiv_2108_04112.exists_prop_multitype_concentration_counterexample`
  (`Papers/arxiv_2108_04112/BranchingConcentration.lean`).
- **Formal repair**:
  - Exact McDiarmid box concentration for $k$ genuinely independent $n$-step walks:
    `Papers.arxiv_2108_04112.independentWalk_box_concentration`
    (`Papers/arxiv_2108_04112/BranchingConcentration.lean`).
  - Many-to-Two second-moment bound and Paley–Zygmund lower tail for critical/supercritical spatial
    branching trees (which replaces Proposition 3.3 in the spreading step):
    `Papers.arxiv_2108_04112.exists_lazyBranchingCount_paley_zygmund_lower`
    (`Papers/arxiv_2108_04112/BranchingSpreading.lean`) and
    `Papers.arxiv_2108_04112.exists_critical_lazyBranchingCount_pos_lower`
    (`Papers/arxiv_2108_04112/BranchingStopping.lean`).

---

### 3. Proposition 4.1 (``, `Compartments_Higher_dimensions_ArXiv_15_12_2021.tex:793-833`, `arXiv:2108.04112v2`) and Repeated Exploration Seed (`L950-981`)

- **Literal statement in source**: Under the assumptions of Theorem 2.2, for any $i \in [k(n)]^d$,
  any initial vertex $v \in C_i^n$, and any exposed per-compartment vertex fraction $\eta \in (0, 1)$
  (at most $\eta m(n)$ vertices exposed per compartment), for every $\delta > 0$, until
  $\delta m(n)$ vertices in some compartment are exposed, $|A_l|$ is stochastically bounded from
  below by a supercritical multinomial multitype branching process $(S_l)_l$ with $\mathbb{E}(N) > 1$
  for $\delta$ small enough (and repeated exploration in Proposition 4.4 starts at arbitrary unseen
  vertices).
- **Note**:
  1. When $\mathbb{P}(D = 0) > 0$ (which is permitted by Theorem 2.2), starting at any vertex $v$
     with $d_n(v) = 0$ immediately yields $\|A_1\| = 0$ identically, refuting domination by any
     branching step $S_1$ with $\mathbb{P}(S_1 \ge 1) > 0$.
  2. For every $d \ge 1$, with $D = \frac{1}{3}\delta_0 + \frac{2}{3}\delta_3$ and $\eta = 3/4 \in (0, 1)$,
     there exist $(k(n), m(n), d_n)$ satisfying all Theorem 2.2 hypotheses ($k(n) \to \infty$,
     $m(n) \to \infty$, $k(n)^d m(n) / n \to 1$, $n / m(n)^{d+2} \to 0$, and uniform degree
     convergence) together with exposed sets $S_{\mathrm{exp}}(n, i)$ of size $\le \frac{3}{4} m(n)$
     covering all degree-$3$ vertices, so every unexposed vertex has degree $0$ and yields
     $\|A_1\| = 0$ identically.
- **Formal counterexample**:
  `Papers.arxiv_2108_04112.exists_prop_exploration_lower_bound_counterexample`
  (`Papers/arxiv_2108_04112/Exploration.lean`).
- **Formal repair**:
  - Restrict the per-compartment vertex/stub exposure budget to a sufficiently small $\delta_{\mathrm{exp}} > 0$
    on the high-probability event `IsMacroBalancedMatching` (`exists_macroBalancedMatching_prob` in
    `BalancedMatching.lean`) and prove one-step truncated size-biased domination from any unexposed
    active half-edge: `Papers.arxiv_2108_04112.exists_truncated_sizeBiased_offspring`
    (`Papers/arxiv_2108_04112/Exploration.lean`).
  - Select positive-degree unseen seeds via `nextUnseenPosDeg` in Proposition 4.4:
    `Papers.arxiv_2108_04112.exists_local_large_component_before_budget`
    (`Papers/arxiv_2108_04112/LocalLargeComponent.lean`).

---

### 4. Proposition 4.3 (``, `Compartments_Higher_dimensions_ArXiv_15_12_2021.tex:871-946`, `arXiv:2108.04112v2`)

- **Literal statement in source**: Under the assumptions of Proposition 4.1, suppose
  $\sum_{i=0}^l \|A_i\| \ge \beta \log m(n)$ for some $l$, and define $T := \inf\{n \mid \|A_n\| = 0\}$.
  Then for $\beta$ large enough, $\mathbb{P}(T < \infty) \le 2 m(n)^{-k}$.
- **Note**: Because $G_n$ has $k(n)^d m(n) < \infty$ vertices, every component exploration
  exhausts its active queue in at most $k(n)^d m(n)$ steps, so $T < \infty$ holds deterministically
  and $\mathbb{P}(T < \infty) = 1 > 2 m(n)^{-K}$ whenever $m(n) \ge 2$ and $K \ge 2$. As the
  source proof indicates (`L935-946`), the intended statement rules out intermediate-sized components
  in $(\beta \log m(n), m(n)^{2/3})$.
- **Formal counterexample**:
  `Papers.arxiv_2108_04112.exists_prop_component_bound_hitting_time_counterexample`
  (`Papers/arxiv_2108_04112/Exploration.lean`).
- **Formal repair**: `Papers.arxiv_2108_04112.exists_component_bound_hitting_time`
  (`Papers/arxiv_2108_04112/LocalExploration.lean`), bounding the probability that
  $\beta \log m(n) < |C_{v_0}| < m(n)^{2/3}$ by $2 m(n)^{-K_{\mathrm{exp}}}$.

---

### 5. Proposition 4.5 (``, `Compartments_Higher_dimensions_ArXiv_15_12_2021.tex:1126-1205`, `arXiv:2108.04112v2`)

- **Literal statement in source**: Let $T = (T_l)_l$ be a Galton–Watson tree with bounded
  offspring distribution $N$ satisfying $\mathbb{E}(N) > 1$ and $T_0 = 1$. Suppose there exists an
  $l$ such that $T_l \ge M_n$ and define $p(n) = \inf\{p \mid T_p \ge M_n\} < \infty$. Then for
  every $0 < \tau < 1$ and every $L > 1$, for $n$ sufficiently large,
  $$\mathbb{P}(p(n) \le L M_n^\tau) \ge 1 - 2 e^{-2 (L - 1) M_n^\tau}.$$
- **Note**: The universal exponent $-2(L - 1) M_n^\tau$ cannot hold independently of the offspring
  law $N$: when $\mathbb{P}(N = 1) = 1 - \delta$ and $\mathbb{P}(N = 2) = \delta$ with small
  $\delta > 0$ (formalized with $\delta = 1/1000$, $M_n = n$, $\tau = 1/2$, and $L = 2$), the tree
  survives and diverges almost surely, yet $\mathbb{P}(p(n) \le 2 \sqrt{n}) < 1 - 2 \exp(-2\sqrt{n})$
  for all sufficiently large $n$.
- **Formal counterexample**:
  `Papers.arxiv_2108_04112.exists_prop_exp_growth_gw_counterexample`
  (`Papers/arxiv_2108_04112/BranchingStopping.lean`).
- **Formal repair**: Distribution-dependent exponential MGF contraction and generation-by-generation
  frontier growth bounds in `Papers.arxiv_2108_04112.exists_adapted_exp_growth_tail`
  (`Papers/arxiv_2108_04112/SpreadingRepair.lean`),
  `Papers.arxiv_2108_04112.growRounds_succ_from_queue_tail_bound`
  (`Papers/arxiv_2108_04112/GenerationGrowth.lean`), and
  `Papers.arxiv_2108_04112.exists_local_seed_fiber`
  (`Papers/arxiv_2108_04112/LocalSeedFrontier.lean`).

---

### 6. Proposition 4.6 (``, `Compartments_Higher_dimensions_ArXiv_15_12_2021.tex:1332-1387`, `arXiv:2108.04112v2`) and Lemma 4.7 (`L1421-1429`)

- **Literal statement in source**:
  1. Proposition 4.6 (`L1332-1340`): Under the assumptions of Proposition 4.1 (prior exposure at
     most $\eta m(n)$ vertices per compartment with $\eta \in (0, 1)$, exploration started at a
     vertex $v \in C_i^n$), assume the active set of the exploration process reaches size
     $m(n)^{2/3}$. Then for every $\epsilon > 0$ and $0 < \tau < 2/3$, for sufficiently large $n$,
     $$\mathbb{P}\left(|C \cap C_i^n| \ge \epsilon m(n)^{2/3 - \tau}\right) \ge \left(1 - 2\exp\left(-\frac{1}{8}\epsilon^2 m(n)^{2/3 - 2\tau}\right)\right)\left(1 - 2 e^{-2 m(n)^{\frac{2}{d}\tau}}\right).$$
  2. Lemma 4.7 (``, `L1421-1426`): States the disjoint-set
     connection bound $\exp(-C |A| |B| / m(n))$ for $A \subset C_i^n$ and $B \subset C_j^n$ with
     $|i - j|_1 \le 1$ without explicitly writing $A \cap B = \emptyset$ when $i = j$, and
     Proposition 4.8 (`L1436-1459`) writes products of marginal probabilities across overlapping
     compartment explorations.
- **Note**:
  1. On the graph side (`exists_prop_spreading_graph_counterexample`): Under all Theorem 2.2 standing
     hypotheses (with $D = \frac{2}{3}\delta_0 + \frac{1}{3}\delta_4$, $k(n) \to \infty$,
     $m(n) \to \infty$, $k(n)^d m(n) / n \to 1$, $n / m(n)^{d+2} \to 0$) and Proposition 4.1's
     prior-exposure hypothesis ($\eta = 1/2$), exposing all degree-$4$ vertices of $C_0^n$ other than
     a degree-$4$ starting vertex $v_0(n) \in C_0^n \setminus E_n(0)$ gives the active-set reaching
     event $\mathrm{Reach} = \{\exists l,\, \|A_l\| \ge m(n)^{2/3}\}$ strictly positive probability
     (realized via a $3$-ary tree rooted at $v_0(n)$ inside a neighboring compartment $C_{i_1}^n$),
     yet on $\mathrm{Reach}$ the explored component in $C_0^n$ always equals $\{v_0(n)\}$ of size
     $1 < \epsilon m(n)^{2/3 - \tau}$ (so the conditional probability is $0$, whereas the RHS lower
     bound is strictly positive for $\tau \in (0, 1/3)$).
     On the branching-walk step (`exists_prop_spreading_branching_step_counterexample`): for
     $M = \lceil m^{2/3} \rceil$ independent 1D lazy random walks of length
     $p = \max(1, \lfloor 2 m^{1/3} \rfloor)$, taking $\epsilon = 10$ gives Markov probability
     $\le 1/5 < 1 - 2\exp(-\frac{1}{8}\epsilon^2 m^{1/3})$ (the proof at `L1358-1374` also invokes
     Proposition 3.3, which fails as noted in item 2).
  2. When $i = j$ and $A = B = \{v\}$ with $d_n(v) = 1$, no self-loop on $v$ can exist
     (`not_connection_self_singleton_of_deg_one`).
- **Formal counterexamples**:
  - `Papers.arxiv_2108_04112.exists_prop_spreading_graph_counterexample` and
    `Papers.arxiv_2108_04112.exists_prop_spreading_branching_step_counterexample`
    (`Papers/arxiv_2108_04112/SpreadingRepair.lean`).
  - `Papers.arxiv_2108_04112.not_connection_self_singleton_of_deg_one`
    (`Papers/arxiv_2108_04112/MacroscopicMatching.lean`).
- **Formal repair**:
  - Multi-probe critical-thinned subtree coupling from a slightly denser seed frontier
    $K_{\mathrm{seed}} = 2 \lceil m(n)^{2/3 - \tau/8} \rceil$ without prior adversarial exhaustion:
    for all sufficiently large step scales $\beta_{\mathrm{step}} \ge \beta_0$ and
    $c_{\mathrm{grow}} \ge c_0$, starting from any $v \in C_i^n$ with $d_n(v) \ge 1$, the
    unconditioned active-frontier event $\mathrm{Active} = \{\sigma \mid K_{\mathrm{seed}} \le |Q_{\mathrm{cur}}|\}$
    has uniform positive probability $\mu(\mathrm{Active}) \ge p_{\mathrm{act}} > 0$, and on
    $\mathrm{Active}$ the component $C_v$ contains at least $\epsilon m(n)^{2/3 - \tau}$ vertices in
    any target compartment $c_{\mathrm{target}}$ within torus distance $c_{\mathrm{dist}} \log m(n)$
    outside stretched-exponential tail
    $3 \exp(-\frac{\log 2}{8} m(n)^{2/3 - \tau/2}) \cdot \mu(\mathrm{Active})$
    (`Papers.arxiv_2108_04112.exists_vertex_spreading_through_compartments` in
    `SubtreeCoupling.lean`, built on `Papers.arxiv_2108_04112.exists_seed_to_spread_fiber` in
    `SubtreeSeedSpread.lean`, together with the compartment-level fiber
    `Papers.arxiv_2108_04112.exists_local_spread_fiber` in `SubtreeCoupling.lean`).
  - Disjoint-set global connection bound `Papers.arxiv_2108_04112.exists_connection_disjoint_sets`
    (`MacroscopicMatching.lean`), sequential conditional fiber connection bound
    `Papers.arxiv_2108_04112.agreesOn_bal_no_edge_le_exp` (`ExplorationSymmetry.lean`), and
    two-scale conditional pair merging `Papers.arxiv_2108_04112.exists_pair_merge_bound`
    (`PairMerge.lean`), proving Propositions 4.8 and 4.9 without assuming independence across
    overlapping explorations.

---

### Note on Conjecture 5.3 (``, `Compartments_Higher_dimensions_ArXiv_15_12_2021.tex:1904-1909`, `arXiv:2108.04112v2`)

As noted by the authors immediately after Conjecture 5.3 (`L1908-1909`), existence of a finite
critical threshold $\lambda^* > 0$ on the circle with $m(n) = \lfloor \lambda \log n \rfloor$
cannot hold for degenerate degree laws with $\mathbb{P}(D \le 1) = 1$ (such as $D \equiv 0$,
formalized in `Papers.arxiv_2108_04112.not_exists_hasCircleLogPhaseTransition_dirac_zero` in
`PercolationCounterexample.lean`). The open conjecture is formalized as the parameterized
predicate `Papers.arxiv_2108_04112.HasCircleLogPhaseTransition`, together with the rigorous lower
bound $\lambda^* \ge -1 / \log \mathbb{P}(D \le 1)$
(`Papers.arxiv_2108_04112.neg_inv_log_le_of_hasCircleLogPhaseTransition`).

## Source & Attribution

- **Title**: *Giant component in the configuration model under geometric constraints*
- **Author(s)**: Ivan Kryven, Rik Versendaal
- **Copyright**: Copyright © 2021 Ivan Kryven, Rik Versendaal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04112 (`arXiv:2108.04112v2`,
  `Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2108_04112.lean` and
  `Papers/arxiv_2108_04112/*.lean`) and companion `README.md` are an AI-generated mathematical
  formalization adapted from the source preprint, including local repairs to intermediate auxiliary
  propositions documented in `## Formalization Notes`. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `HasCircleLogPhaseTransition`
  and `IsCircleLogPhaseTransitionAt` (open Conjecture 5.3, assumed in
  `Papers.arxiv_2108_04112.neg_inv_log_le_of_hasCircleLogPhaseTransition` and
  `Papers.arxiv_2108_04112.neg_inv_log_le_of_isCircleLogPhaseTransitionAt`).

## Overview & Canonical Carriers

The compartment configuration model partitions $k(n)^d m(n)$ vertices into $k(n)^d$ compartments
indexed by the discrete $d$-dimensional torus $(\mathbb{Z} / k(n)\mathbb{Z})^d$ (with $m(n)$
vertices per compartment) and sequentially pairs uniformly chosen unmatched half-edges whose
endpoints lie in nearest-neighbor Lee-metric compartments ($|i - j|_1 \le 1$).

- **Torus geometry & Lee metric**: `Fin d → ZMod k`, `ProbabilityTheory.torusLeeDist`,
  `ProbabilityTheory.torusBall`, `ProbabilityTheory.intToTorus`
  (`PaperLib.Probability.RandomWalk.TorusWalk`).
- **Configuration-model half-edges & multigraphs**: `SimpleGraph.HalfEdge`
  (`PaperLib.Probability.Combinatorics.ConfigurationModel.Basic`), `Graph`,
  `Graph.ConnectedComponent` (`Mathlib.Combinatorics.Graph.Basic`,
  `TauCeti.Combinatorics.Graph.Connectivity.Component`), preserving both self-loops and parallel
  edges via `toCompartmentGraph`.
- **Two-stage Galton-Watson trees & size-biasing**: `ProbabilityTheory.natSizeBias`,
  `ProbabilityTheory.shiftedNatSizeBias` (`PaperLib.Probability.Distributions.CountConvergence`),
  `TauCeti.Probability.pgf`, `ProbabilityTheory.gwExtinctionProb`,
  `ProbabilityTheory.IsSupercriticalOffspring`
  (`PaperLib.Probability.BranchingProcess.Extinction`), and
  `ProbabilityTheory.gwTwoStageTreeMeasure`
  (`PaperLib.Probability.BranchingProcess.TreeMeasure`).
- **Lazy lattice walk local limit bounds**: `ProbabilityTheory.lazyLatticeStepMeasure`,
  `ProbabilityTheory.lazyLatticePositionMeasure`,
  `ProbabilityTheory.exists_lazyLatticeWalk_diag_bounds`,
  `ProbabilityTheory.exists_lazyLatticeWalk_ball_lower`, and
  `ProbabilityTheory.exists_lazyLatticeWalk_sphere_lower` in the reusable domain leaf
  `PaperLib/Probability/RandomWalk/LatticeWalk/LazyLocalLimit.lean` (paired 1:1 with
  `PaperLib/Probability/RandomWalk/LatticeWalk/LazyLocalLimit`).

## Module Architecture

- **Model, concentration & macroscopic balance**:
  - `Defs.lean`, `Model.lean`: torus compartments, allowed half-edge matchings, sequential pairing
    law `compartmentModelPMF` / `compartmentModelMeasure`, `toCompartmentGraph`, `componentFinset`,
    `largestComponentSize`, `ConvergentDegreeSeq`, and `twoStageExtinctionProb`.
  - `Concentration.lean`: Appendix Theorems A.1 and A.2 (scalar and vector McDiarmid inequalities).
  - `MacroscopicMatching.lean`, `PoolBalance.lean`, `BalancedMatching.lean`, `MatchingTrace.lean`:
    Lemma 4.7 global disjoint-set connection bound, inter-compartment edge-count concentration, and
    high-probability macroscopic balance `IsMacroBalancedMatching`.
- **Spatial branching processes (Section 3)**:
  - `BranchingProcess.lean`, `UlamHarrisBranching.lean`, `BranchingConcentration.lean`,
    `BranchingSpreading.lean`, `BranchingStopping.lean`: multitype multinomial branching process,
    Proposition 3.1 ($n = 1$ identity, $n = 2$ counterexample, Many-to-One expectation identity),
    Lemma 3.2 lazy walk spreading lower bound, Proposition 3.3 counterexample and Many-to-Two
    Paley-Zygmund repair, Lemma 4.2 stopping-time tail bound, and Proposition 4.5 counterexample.
- **Local exploration & local large component (Section 4.1)**:
  - `Exploration.lean`, `ExplorationSymmetry.lean`, `StubExplorer.lean`, `StubInvariants.lean`,
    `FiberMartingale.lean`, `AttemptClosure.lean`, `RepeatedExploration.lean`,
    `LocalExploration.lean`, `LocalLargeComponent.lean`: conditional exchangeability on balanced
    fibers, sequential connection bound `agreesOn_bal_no_edge_le_exp`, amended Proposition 4.1
    one-step truncated size-biased domination, amended Proposition 4.3 component-size gap
    $(\beta \log m(n), m(n)^{2/3})$, and Proposition 4.4 repeated local exploration.
- **From local to global & giant component size (Sections 4.2–4.4 & Theorem 2.2)**:
  - `SpreadingRepair.lean`, `GenerationGrowth.lean`, `LocalSeedFrontier.lean`: repaired
    Proposition 4.5 exponential frontier growth and balanced-fiber seed frontier.
  - `SubtreeStep.lean`, `SubtreeKernel.lean`, `SubtreeMachine.lean`, `SubtreeProbeFiber.lean`,
    `MultiProbeMachine.lean`, `SubtreeSeedSpread.lean`, `SubtreeCoupling.lean`: critical-thinned
    subtree probes and repaired Proposition 4.6 (`exists_seed_to_spread_fiber`,
    `exists_vertex_spreading_through_compartments`, `exists_local_spread_fiber`).
  - `BFSTraceLaw.lean`, `LocalTreeCoupling.lean`, `VertexTreeCoupling.lean`,
    `VertexComponentSize.lean`: Proposition 4.10 uniform-vertex extinction convergence and
    two-vertex Chebyshev second-moment concentration.
  - `VertexSpread.lean`, `PairMerge.lean`, `GlobalComponent.lean`, `GiantComponent.lean`: two-scale
    conditional pair merging (`exists_pair_merge_bound`), Proposition 4.8
    (`tendsto_large_global_component`), Proposition 4.9 (`exists_giant_component_description`), and
    Theorem 2.2 (`tendsto_giant_component_twoStageExtinctionProb`, `exists_giant_component`,
    `exists_giant_component_model_witness`).
- **Comparison with standard configuration model & percolation (Section 5)**:
  - `Counterexample.lean`, `PercolationCounterexample.lean`: Proposition 5.1 (1D circle and
    high-dimensional subcritical site-percolation regime), Remark 5.2 ($m(n) = \lfloor \lambda \log n \rfloor$),
    Conjecture 5.3 (`HasCircleLogPhaseTransition` and $\lambda^* \ge -1 / \log p$ lower bound), and
    Remark 5.4 ($p^* = 1$ bond-percolation threshold on fixed-size circle compartments).

## Source-to-Lean Correspondence

All line numbers refer to `Compartments_Higher_dimensions_ArXiv_15_12_2021.tex` (`arXiv:2108.04112v2`).

| Source Item | TeX Lines / Label | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Compartment configuration model $G_n$ | L279–335 (`section:model`) | `CompartmentVertex`, `compartmentModelPMF`, `compartmentModelMeasure`, `toCompartmentGraph`, `largestComponentSize` | `Defs.lean`, `Model.lean` |
| Assumption 2.1 (Convergent degree sequence) | L338–351 (`assumption:convergent_deg_seq`) | `ConvergentDegreeSeq`, `exists_subset_deg_sum_le_of_convergentDegreeSeq` | `Model.lean` |
| **Theorem 2.2** (Giant component & logarithmic bound on other clusters) | L357–367, L1751–1815 (`theorem:giant_component`) | `exists_giant_component`, `tendsto_giant_component_twoStageExtinctionProb`, `tendsto_prob_abs_smallComponent_fraction_sub_extProb`, `exists_giant_component_model_witness` | `GiantComponent.lean`, `VertexComponentSize.lean` |
| Remark 2.3 (Size-biased two-stage Galton-Watson extinction $\rho \in [0, 1)$) | L369–371 (`remark:size_biased`) | `twoStageExtinctionProb`, `gwTwoStageTreeMeasure_real_hasInfiniteUlamHarrisRay_eq`, `isSupercriticalOffspring_shiftedNatSizeBias`, `twoStageExtinctionProb_mem_Ico` | `Model.lean` |
| Proposition 3.1 (Multitype branching vs. random walks) | L425–439 (`prop:Branching_process_RW`) | `exists_prop_branching_process_rw_counterexample` ($n=2$ disproof), `multitypeMultinomialGenPMF_one_single_eq_independentWalkHistPMF` ($n=1$), `tsum_multitypeMultinomialGenPMF_count_eq_mean` (Many-to-One repair) | `BranchingProcess.lean`, `UlamHarrisBranching.lean` |
| Lemma 3.2 (Lazy walk spreading probability on $\mathbb{Z}^d$) | L471–557 (`lemma:spreading_prob`) | `exists_lazy_walk_spreading_prob` | `BranchingProcess.lean` |
| Proposition 3.3 (Spatial branching box concentration) | L562–639 (`prop:multitype_concentration`) | `exists_prop_multitype_concentration_counterexample` (disproof), `independentWalk_box_concentration`, `exists_lazyBranchingCount_paley_zygmund_lower` (Many-to-Two Paley-Zygmund repair) | `BranchingConcentration.lean`, `BranchingSpreading.lean` |
| Proposition 4.1 (Exploration step offspring domination) | L793–833 (`prop:exploration_lower_bound_vector`) | `exists_prop_exploration_lower_bound_counterexample` (disproof for unrestricted $\eta, v$), `exists_truncated_sizeBiased_offspring` (repaired balanced-fiber domination) | `Exploration.lean` |
| Lemma 4.2 (Stopping-time bound for drift-$>0$ integer walk / GW forest) | L837–867 (`lemma:bounding_stopping_time`) | `exists_gwForest_hitting_zero_le_exp`, `exists_lampertiProcess_hitting_zero_le_exp` | `BranchingStopping.lean` |
| Proposition 4.3 (Component-size gap dichotomy) | L871–946 (`prop:component_bound_hitting_time`) | `exists_prop_component_bound_hitting_time_counterexample` ($T < \infty$ disproof), `exists_component_bound_hitting_time` (repaired $(\beta \log m, m^{2/3})$ gap bound) | `Exploration.lean`, `LocalExploration.lean` |
| Proposition 4.4 (Existence of local large component) | L950–981 (`prop:existance_local_large_component`) | `exists_local_large_component_before_budget` | `LocalLargeComponent.lean` |
| Proposition 4.5 (Exponential frontier growth of GW / exploration) | L1126–1205 (`prop:exp_growth_GW`) | `exists_prop_exp_growth_gw_counterexample` (universal-rate disproof), `exists_adapted_exp_growth_tail`, `exists_local_seed_fiber` (offspring-adapted repair) | `BranchingStopping.lean`, `SpreadingRepair.lean`, `LocalSeedFrontier.lean` |
| Proposition 4.6 (Spreading through compartments) | L1332–1387 (`prop:spreading_through_components`) | `exists_prop_spreading_graph_counterexample`, `exists_prop_spreading_branching_step_counterexample` (disproofs), `exists_seed_to_spread_fiber`, `exists_vertex_spreading_through_compartments`, `exists_local_spread_fiber` (multi-probe subtree repair) | `SpreadingRepair.lean`, `SubtreeSeedSpread.lean`, `SubtreeCoupling.lean` |
| Lemma 4.7 (Connection between disjoint sets in neighbor compartments) | L1421–1429 (`lemma:connection_disjoint_sets`) | `exists_connection_disjoint_sets`, `not_connection_self_singleton_of_deg_one`, `agreesOn_bal_no_edge_le_exp` | `MacroscopicMatching.lean`, `ExplorationSymmetry.lean` |
| **Proposition 4.8** (Global component dense in every compartment) | L1444–1484 (`prop:large_global_component`) | `exists_pair_merge_bound`, `tendsto_global_seed_and_merge`, `tendsto_large_global_component` | `PairMerge.lean`, `GlobalComponent.lean` |
| **Proposition 4.9** (Identification & uniqueness of giant component) | L1578–1621 (`prop:giant_component_discription`) | `exists_giant_component_description` | `GiantComponent.lean` |
| **Proposition 4.10** (Uniform-vertex convergence to extinction probability $\rho$) | L1630–1711 (`eq:prob_convergence_extinction`) | `tendsto_uniformVertex_component_le_extProb` | `VertexComponentSize.lean` |
| **Proposition 5.1** (Absence of giant component for fixed-size compartments) | L1842–1896 (`prop:counter_example`) | `tendsto_largestComponent_div_zero_circle_const`, `tendstoInMeasure_largestComponent_div_zero_circle_const`, `tendsto_largestComponent_div_zero_high_dim`, `exists_counterexample_supercritical_degree_law` | `Counterexample.lean` |
| Remark 5.2 ($m(n) = \lfloor \lambda \log n \rfloor$ subcritical threshold $\lambda < -1 / \log p$) | L1898–1900 (`remark:compartment_size_percolation`) | `tendsto_largestComponent_div_zero_circle_log`, `tendstoInMeasure_largestComponent_div_zero_circle_log`, `tendsto_largestComponent_div_zero_circleLogSize` | `PercolationCounterexample.lean` |
| Conjecture 5.3 (Circle logarithmic compartment phase transition) | L1904–1909 (`conjecture:phase_transition`) | `IsCircleLogPhaseTransitionAt`, `HasCircleLogPhaseTransition`, `neg_inv_log_le_of_hasCircleLogPhaseTransition`, `not_exists_hasCircleLogPhaseTransition_dirac_zero` | `PercolationCounterexample.lean` |
| Remark 5.4 (Bond percolation critical threshold $p^* = 1$ on circle) | L1910–1912 | `bondPercolatedGraph`, `tendsto_percolated_largestComponent_div_zero_circle`, `tendstoInMeasure_percolated_largestComponent_div_zero_circle`, `tendsto_bondThinned_largestComponent_div_zero_circle` | `PercolationCounterexample.lean` |
| **Theorem A.1** (Scalar McDiarmid bounded-differences inequality) | L2006–2015 (`theorem:McDiarmid`) | `mcdiarmid_inequality_fintype`, `mcdiarmid_inequality` | `Concentration.lean` |
| **Theorem A.2** (Vector McDiarmid inequality in $\ell^\infty$ norm) | L2023–2053 (`theorem:McDiarmid_vector`) | `mcdiarmid_vector_inequality_fintype`, `mcdiarmid_vector_inequality`, `exists_mcdiarmid_vector_witness` | `Concentration.lean` |
