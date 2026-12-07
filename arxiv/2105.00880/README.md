# Stochastic processes with competing reinforcements (`arXiv:2105.00880`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Dirk Erhard and Guilherme Reis, *Stochastic processes with competing
reinforcements* (`arXiv:2105.00880`, *The Annals of Applied Probability*, DOI
`10.1214/24-aap2073`), proved entirely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Stochastic processes with competing reinforcements*
- **Author(s)**: Dirk Erhard, Guilherme Reis
- **Copyright**: Copyright © 2024 Dirk Erhard, Guilherme Reis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00880 (`arXiv:2105.00880v2`); DOI: https://doi.org/10.1214/24-aap2073; The Annals of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every numbered theorem, proposition, lemma, remark, and concrete graph example in Sections 1–5
and Appendix A of `ER_Polynomial_Reinforcement_RW-R2.tex` is
formalized faithfully inside `namespace Papers.arxiv_2105_00880` under standard Lean axioms:

- **Non-Conservative Zero Range Process (NCZR)**:
  - **Theorem 2.1**: Rubin's monopoly theorem for the auxiliary
    Balls-in-Bins Markov chain (`nczrRefLaw_monopoly_eq_one`,
    `ballsInBins_monopolistic_regime`).
  - **Lemma 3.1** (Eqs. `(3.4)`–`(3.5)`): exact
    finite-horizon Radon–Nikodym product formula (`nczrRnRatio_eq_prod`), supercritical uniform
    lower bound (`nczrRnRatio_exists_pos_lower_bound`), and subcritical vanishing supremum
    (`nczrRnRatio_eventually_lt`).
  - **Theorem 1.1**: complete NCZR phase transition
    (`nczr_phase_transition`, `nczr_supercritical_creat_and_mon_eq_one`,
    `nczr_subcritical_creat_eq_zero`, `nczr_subcritical_mon_eq_zero`).
- **Multi-Particle Ant Random Walk**:
  - **Proposition 4.4(a–e)**: verification of condition `(4.6)`
    (`SatisfiesA2`) across all five weight families (summable $W_1^{-1}$ with antitone $W_2$,
    $k^p + 1$ and positive polynomials, $W_1(k) = k (\log^+ k)^p + 1$, $W_2(k) = (\log^+ k)^q$,
    $\mathcal{P}_{\ge}/\mathcal{P}_{\le}$ with $\Sigma(W_2/W_1) < \infty$, and exponential
    weights $W_1(k) = e^{\beta k}$, $0 < W_2(k) \le e^{\alpha k}$).
  - **Remark 4.5** (Section 4, lines 1029–1030): formal statement of the open expectation for
    exponential weights $W_1(k) = e^{\beta k}$, $0 < W_2(k) \le e^{\alpha k}$ under
    $\beta > \alpha > 0$ (`AntExpLocalizationConjecture`), together with the unconditionally proved
    $\beta > \Delta(G)\alpha$ regime (`ant_exp_localization_of_maxDegree_mul_lt` in
    [`AntPhaseTransition.lean`](Papers/arxiv_2105_00880/AntPhaseTransition.lean)).
  - **Section 4.1 (Infinite graphs)** (lines 1034–1053): bounded-degree condition and exhaustion
    class $\mathcal{G}$ (`HasBoundedDegree`, `graphSupDegree`, `IsInfiniteExhaustionGraph`),
    proof that $\mathbb{Z}^d \in \mathcal{G}$ for all $d \ge 2$
    (`intLatticeGraph_isInfiniteExhaustionGraph`), locally finite countable-graph Ant RW Markov
    kernel and law with exact finite-graph consistency (`AntInfState`, `infAntPMF`,
    `infAntKernel`, `infAntLaw`, `infAntPMF_map_toPair_eq_antPMF`), $\mathbb{Z}^2$ joint
    non-vacuity check (`intLatticeGraph_section41_joint_nonvacuity`), and the formal statement
    of the unproved infinite-graph extension remark citing `arXiv:1911.07295`
    (`InfiniteGraphLocTrappRemark` in [`InfiniteGraphRemark.lean`](Papers/arxiv_2105_00880/InfiniteGraphRemark.lean)).
  - **Lemma 5.1 & Remark 5.2**: almost-sure
    finiteness of $\tau$ and iterated $\tau_\rho$, positive out-degree of $D_\tau$, directed
    circuits in every component of $D_\tau$, and all-time confinement of $\vec{Y}^\tau$.
  - **Lemma 5.3 & Remark 5.4** (Eqs. `(5.6)`–`(5.7)`): path lifting, exact factorization
    (`antRnRatio_eq_prod`), uniform lower bound under `SatisfiesA2`
    (`antRnRatio_lower_bound_of_satisfiesA2`), and vanishing upper bound under
    $\Sigma(W_2/W_1) = \infty$ (`antRnRatio_eventually_lt`).
  - **Lemma 5.5**: almost-sure infinite stepping of all $N$ walkers
    (`allWalkersMoveIO`), vertex-departure embedding into Balls-in-Bins (`antAuxLaw_double_out_null`),
    and 1-factor directed cycle decomposition (`antAuxLaw_stopDigraph_antAuxTrapSet_eq_one_of_lem55`).
  - **Theorems 4.1 & 4.3**: absence of
    monotonicity (`ant_monotEvent_eq_zero_of_seriesSum_eq_top`) and very strong localization
    (`ant_very_strong_localization`).
  - **Theorem 1.2, Remark 1.3, & Figures 3–4**: phase transition for both $k^p + 1$
    (`ant_rpow_add_one_phase_transition`) and pure power weights
    (`ant_nczrCreateWeight_phase_transition`), sharpness of $\Sigma(W_1^{-1}) < \infty$
    (`ant_remark_1_3`), and a complete joint non-vacuity witness on the 10-vertex graph of
    Figure 3 with the disjoint 4-cycles of Figure 4 (`fig1Graph_joint_nonvacuity`).

Minor boundary conditions and statement discrepancies identified during formalization (each
accompanied by a compiling counterexample on canonical carriers) are documented in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| --- | --- |
| [`ZeroRangeDefs`](Papers/arxiv_2105_00880/ZeroRangeDefs.lean) | Path space notation, NCZR transitions, weights, `nczrKernel`, `nczrLaw`, `nczrRefLaw`, `nczrRnRatio` |
| [`ZeroRangeRadonNikodym`](Papers/arxiv_2105_00880/ZeroRangeRadonNikodym.lean) | Lemma 3.1 (Eqs. `(3.4)`–`(3.5)`): product representation, uniform lower and upper bounds |
| [`ZeroRangePhaseTransition`](Papers/arxiv_2105_00880/ZeroRangePhaseTransition.lean) | Theorem 2.1, stopping-time shifts, and Theorem 1.1 |
| [`GraphPrelims`](Papers/arxiv_2105_00880/GraphPrelims.lean) | `UndirectedCircuit`, `DirectedCircuit`, `latticeDigraph`, `MemPLe`, `MemPGe`, `ShiftBounded`, `IsPhiSeq`, `SatisfiesA2` |
| [`AntDefs`](Papers/arxiv_2105_00880/AntDefs.lean) | Signed weights, crossing matrix, flow conservation, `antKernel`, `antLaw`, `antStopDigraph`, `antAuxLaw`, events |
| [`StoppingDigraph`](Papers/arxiv_2105_00880/StoppingDigraph.lean) | Flow conservation, out-degree `≥ 1`, cycle existence, Lemma 5.1, Remark 5.2 |
| [`ReinforcementExamples`](Papers/arxiv_2105_00880/ReinforcementExamples.lean) | Degree `≥ 3` lemma, `(4.6) ⟹ Σ(W₁⁻¹) < ∞`, degree-2 sharpness, Proposition 4.4(a–e) |
| [`AntPathLifting`](Papers/arxiv_2105_00880/AntPathLifting.lean) | Path lifting along `D`, step probabilities, `antRnRatio_eq_prod`, and `antRnRatio ≤ 1` |
| [`AntRadonNikodymLower`](Papers/arxiv_2105_00880/AntRadonNikodymLower.lean) | Lemma 5.3 Part 2 (Eq. `(5.7)`): uniform positive lower bound under `SatisfiesA2` |
| [`AntRadonNikodym`](Papers/arxiv_2105_00880/AntRadonNikodym.lean) | Lemma 5.3 Part 1 (Eq. `(5.6)`) and Remark 5.4 |
| [`AuxCycleDecomp`](Papers/arxiv_2105_00880/AuxCycleDecomp.lean) | `allWalkersMoveIO` a.s., unicyclic out-degree `1`, and 1-factor directed cycle decomposition |
| [`AuxLocalization`](Papers/arxiv_2105_00880/AuxLocalization.lean) | Vertex-departure Balls-in-Bins embedding and Lemma 5.5 |
| [`AntLocalization`](Papers/arxiv_2105_00880/AntLocalization.lean) | Shifted stopping times $\tau_\rho$, break times $\sigma_k$, Theorem 4.1, Theorem 4.3 |
| [`AntPhaseTransition`](Papers/arxiv_2105_00880/AntPhaseTransition.lean) | Theorem 1.2, Remark 1.3, 10-vertex Figure 3–4 witness (`fig1Graph_joint_nonvacuity`), and Remark 4.5 |
| [`InfiniteGraphRemark`](Papers/arxiv_2105_00880/InfiniteGraphRemark.lean) | Section 4.1 class $\mathcal{G}$, $\mathbb{Z}^d \in \mathcal{G}$ ($d \ge 2$), countable-graph `infAntLaw`, and `InfiniteGraphLocTrappRemark` |
| [`Errata`](Papers/arxiv_2105_00880/Errata.lean) | Compiling counterexamples on canonical carriers for all statement discrepancies and omitted boundary hypotheses |
| [`Papers.arxiv_2105_00880`](Papers/arxiv_2105_00880/) | Top-level module re-exporting all submodules |

## Formalization Notes

Mathematical discrepancies and missing boundary hypotheses observed while formalizing Dirk Erhard
and Guilherme Reis, *Stochastic processes with competing reinforcements* (`arXiv:2105.00880`, *The
Annals of Applied Probability*, DOI `10.1214/24-aap2073`, source file
`ER_Polynomial_Reinforcement_RW-R2.tex`). Every mathematical
counterexample below is formalized and proved under standard Lean axioms in
[`Errata.lean`](Papers/arxiv_2105_00880/Errata.lean).

### 1. Vertex-Induced Infinite Graphs ($G^\infty$, $\mathcal{D}^\infty$) vs. Infinitely Crossed Arcs

- **Source location**: `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 4 (lines 895–914), Section 5
  (Eq. `(5.8)`, lines 1143–1147), and Section 5.3 (Lemma `5.5`, lines 1172–1182).
- **Discrepancy**: $\mathcal{D}_\tau^\infty = (\mathcal{V}_\tau^\infty, \vec{\mathcal{E}}_\tau^\infty)$
  (and similarly $G^\infty$) is defined as the **vertex-induced** subgraph on vertices visited
  infinitely often, taking every arc $(v, w) \in \vec{E}_\tau$ with both endpoints in
  $\mathcal{V}_\tau^\infty$. However, the cycle-decomposition step of Section 5.3 uses the fact that
  each vertex in $\mathcal{V}_\tau^\infty$ has only one outgoing arc **crossed infinitely often**
  (`antInfArcDigraph`). Unused chords between infinitely visited vertices can remain in the
  vertex-induced subgraph `antInfInducedDigraph`, preventing any vertex-disjoint circuit
  decomposition of $\mathcal{D}_\tau^\infty$ or $G^\infty$.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_K4_induced_digraph_vs_crossed_arcs` and `erratum_K4_undirected_induced_vs_crossed_edges`
    exhibit a 5-arc oriented subgraph `k4ChordDigraph` of $K_4$ (`0 → 1 → 2 → 3 → 0` plus chord
    `0 → 2`) and periodic trajectory `k4CycleTraj` (`0, 1, 2, 3, 0, …`) in
    $\mathcal{A}^\uparrow(D) \cap \mathcal{C}^\uparrow(D)$, where `antInfInducedDigraph` contains
    `(0, 2)` and admits no vertex-disjoint directed cycle (or undirected circuit) decomposition.
  - `erratum_K4_stopDigraph_locTrapp` realizes `k4ChordDigraph` as an exact stopping digraph
    `antStopDigraph K_4 x₀ k4StopCross` satisfying `HasAntFlowInvariant` and
    `antEndSet x₀ ⊆ antStrongSet 1 k4StopCross`, with lifted trajectory in `antMonotEvent` and
    `antLocTrappEvent`.
- **Sharp repair**: Define `antAuxTrapSet` and `antLocTrappEvent` using `antInfArcDigraph` (the arcs
  crossed infinitely often), which coincides with a vertex-disjoint union of directed circuits on
  the event $\mathcal{C}^\uparrow(D_\tau)$ proved in `AuxCycleDecomp.lean` and
  `AuxLocalization.lean`.

### 2. Degree-2 Counterexample to `(4.6) ⟹ Σ(W₁⁻¹) < ∞` in Theorem 4.3

- **Source location**: `ER_Polynomial_Reinforcement_RW-R2.tex`, Theorem 4.3 (lines 1003–1005).
- **Discrepancy**: Theorem 4.3 asserts unconditionally (whenever $G$ has at least one circuit) that
  condition Eq. `(4.6)` (`SatisfiesA2`) implies $\Sigma(W_1^{-1}) < \infty$. If every vertex of
  $G$ has degree at most $2$ (for instance a unicyclic triangle $C_3$, which has `maxDegree = 2`),
  then Eq. `(4.6)` only restricts degree-$2$ flow sequences, which balance positive and negative
  crossings symmetrically when $W_1 \equiv 1$ and $W_2(k) = (1/2)^k$.
- **Counterexample (`Errata.lean` & `ReinforcementExamples.lean`)**:
  `erratum_C3_satisfiesA2_not_summable_inv` proves that on the connected cyclic graph
  `C₃ = (⊤ : SimpleGraph (Fin 3))` (`maxDegree = 2`), $W_1 \equiv 1$ and $W_2(k) = (1/2)^k$
  satisfy `SatisfiesA2 C₃.maxDegree N W₁ W₂` for all $N \in \mathbb{N}$ while
  `¬ Summable (fun k ↦ (W₁ k)⁻¹)`.
- **Sharp repair**: In `ant_very_strong_localization` (`AntLocalization.lean`), the implication
  `SatisfiesA2 → Summable (fun k ↦ (W₁ k)⁻¹)` carries the sharp two-circuit hypothesis
  `¬ Subsingleton (UndirectedCircuit G)` (which forces `3 ≤ G.maxDegree` by
  `three_le_maxDegree_of_not_subsingleton_undirectedCircuit`); on graphs with one circuit,
  $\mathbb{P}(\mathrm{Monot}) = 1$ and $\mathbb{P}(\mathrm{LocTrapp}) = 1$ still hold unconditionally
  via the unicyclic argument (`antAuxTrapSet_of_unicyclic_mem`).

### 3. Non-Uniformity of Horizon Threshold `m₀` in Initial Particle Count and Initial Flow

- **Source location**: `ER_Polynomial_Reinforcement_RW-R2.tex`, Lemma 3.1(2) (Eq. `(3.5)`,
  lines 687–696) and Lemma 5.3(1) (Eq. `(5.6)`, lines 1125–1130).
- **Discrepancy**:
  - Lemma 3.1 asserts *"irrespective of the choice of $H(0)$"* that for $p \le 1 + \max\{q, r\}$
    and $\varepsilon > 0$ there exists $m_0 = m_0(\varepsilon, p, q, r, \Delta(G))$ (independent of
    $\eta_0 = H(0)$) with $\sup_{\eta_0^m \in \mathcal{A}^+} \frac{dH}{dK}(\eta_0^m) < \varepsilon$
    for all $m \ge m_0$.
  - Similarly, Lemma 5.3(1) states $m_0 = m_0(\varepsilon, W_1, W_2, \Delta(G))$ independently of
    the initial positive flow $F_0^+$ at the stopping time $\tau$, although the proof in Section 5.2
    (line 1397) uses a bound involving $F_0^+$.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_nczr_m0_depends_on_initial_count`: on $K_2$ with $p = 1, q = r = 0$, no $m_0$ works
    uniformly over $\eta_0 = (4 m_0 + 1, 0)$ along `k2CreatePrefix M m₀` (ratio remains $> 1/2$).
  - `erratum_ant_m0_depends_on_initial_flow`: on $C_3$ with $N = 1$, $W_1(k) = k + 1$,
    $W_2(k) = 1$, no $m_0$ works uniformly over stopping configurations `(x₀, c3BalancedCross (2 * m₀ + 2))`
    along `c3CyclePrefix m₀` (ratio remains $> 1/2$).
- **Sharp repair**: Fix the initial configuration $\eta_0$ in `nczrRnRatio_eventually_lt`
  (`ZeroRangeRadonNikodym.lean`), and parameterize $m_0$ either by an explicit flow bound $F_0$ in
  `antRnRatio_eventually_lt_of_bound` or by the fixed stopping state `(x₀, c₀)` in
  `antRnRatio_eventually_lt` (`AntRadonNikodym.lean`).

### 4. Boundary Regimes in NCZR Theorem 1.1(1), Lemma 3.1(2), and Ant RW Theorem 1.2(1)

- **Source location**: `ER_Polynomial_Reinforcement_RW-R2.tex`, Theorem 1.1(1) (lines 195–197),
  Lemma 3.1(2) (Eq. `(3.5)`, line 696), and Theorem 1.2(1) (lines 256–258).
- **Discrepancies and counterexamples (`Errata.lean`)**:
  1. *Single-vertex graph ($|V| = 1$) in Theorem 1.1(1)*: On `G₁ = (⊥ : SimpleGraph (Fin 1))`,
     every vertex has degree `0`, so the jump exponent $r$ has no effect. Thus $p = 2, q = 0, r = 100$
     satisfies $p \le 1 + \max\{q, r\}$, yet $\mathbb{P}_{\eta_0}(\mathrm{Creat}) = 1$ and
     $\mathbb{P}_{\eta_0}(\mathrm{Mon}) = 1$ (`erratum_nczr_single_vertex_creat_eq_one`).
  2. *Negative exponents $p < 0, \max\{q, r\} < -1$ under $0^p = 1$ in Lemma 3.1(2)*:
     Under the stated convention $0^p = 1$, setting $p = -1/2$ and $q = r = -3/2$ gives
     $p \le 1 + \max\{q, r\}$, yet along pure creation at site `0` on $K_2$ starting from `(1, 0)`,
     $\frac{dH}{dK}$ stays uniformly bounded below by $\delta > 0$ along prefixes that keep site
     `1` empty (`erratum_nczr_negative_exponent_rnRatio_lower_bound`). Theorem 1.1(1) itself still
     holds without any restriction on $p < 0$ once $|V| \ge 2$ (`ZeroRangePhaseTransition.lean`),
     since an empty site receives a particle with probability $\ge 1/|V|$ at each step.
  3. *Negative exponent $p < 0$ for pure power weights under Theorem 4.1's `MemPLe` hypothesis*:
     Under $0^p = 1$, `nczrCreateWeight p` violates the Theorem 4.1 hypothesis `MemPLe` whenever
     $p < 0$ (`erratum_ant_negative_exponent_not_memPLe`), whereas shifted power weights
     $W_1(k) = k^p + 1$ satisfy `MemPLe` for all $p \in \mathbb{R}$, proving Theorem 1.2(1)
     unconditionally for all $p, q \in \mathbb{R}$ in `ant_rpow_add_one_phase_transition`.
- **Sharp repair**: Require `G.Connected` and `Nontrivial V` ($|V| \ge 2$) in
  `nczrRnRatio_eventually_lt` and `nczr_subcritical_creat_eq_zero`, require
  `0 ≤ p ∨ -1 ≤ max q r` in `nczrRnRatio_eventually_lt` (while proving `nczr_subcritical_creat_eq_zero`,
  `nczr_subcritical_mon_eq_zero`, and `nczr_phase_transition` for all $p, q, r \in \mathbb{R}$),
  and separate `ant_rpow_add_one_phase_transition` (all $p, q \in \mathbb{R}$) from
  `ant_nczrCreateWeight_phase_transition` ($0 \le p$ in Case 1).

### 5. Display Typo in Ant RW Transition Equation (4.1)

- **Source location**: `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 4 (Eq. `(4.1)`,
  lines 878–881).
- **Discrepancy**: In the denominator of Eq. `(4.1)`, the summation writes
  $\sum_{w : w \sim X_i(n-1)} W(c_{n-1}(X_i(n-1), u))$ (repeating `u` instead of `w`), and omits the
  $1/N$ factor corresponding to choosing walker `i` uniformly from $[N]$. Our kernel definition
  `antPMF` / `antKernel_apply_step` (`AntDefs.lean`) uses the intended variable `w` in the
  denominator sum together with the factor $1/N$.
