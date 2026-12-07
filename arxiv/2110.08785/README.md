# Correct Probabilistic Model Checking with Floating-Point Arithmetic (`arXiv:2110.08785v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Arnd Hartmanns, *"Correct Probabilistic Model Checking with Floating-Point Arithmetic"* (`arXiv:2110.08785v1`, 2021). All formalizable mathematical definitions, examples, algorithms, and theorems from the compiled source (`main.tex`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems. Three minor pseudocode/termination discrepancies in Algorithms 1 and 2 are documented in [`## Formalization Notes`](#formalization-notes), each paired with a compiling counterexample and a verified sharp repair. Empirical x86-64 hardware runtime measurements (Section 5 scatter plots on systems I11w, AMDw, I4x, and IPx) lie outside the scope of mathematical formalization.

## Source & Attribution

- **Title**: *Correct Probabilistic Model Checking with Floating-Point Arithmetic*
- **Author(s)**: Arnd Hartmanns
- **Copyright**: Copyright © 2021 Arnd Hartmanns (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08785v1 (`arXiv:2110.08785v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

Rather than re-implementing standard measure-theoretic probability or graph foundations, this formalization directly builds on:

- **Mathlib**: `PMF` (`Mathlib.Probability.ProbabilityMassFunction.Basic`), `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `EReal`, `ENNReal`, `Finset`, and `Filter.Tendsto`.
- **TauCeti**: `TauCeti.Probability.Kernel.PMF` (`ProbabilityTheory.Kernel.ofPMF`), `TauCeti.Probability.Process.MarkovChain` (`TauCeti.Probability.Process.markovChainLaw`), and `TauCeti.Probability.MarkovChain.MarkovProperty` (`TauCeti.Probability.MarkovChain.markovChainLaw_map_shift_iterate`) for the cylinder-set path probability measure $\mathbb{P}_\mathfrak{s}^{M,s}$ and one-step Markov shift identity.
- **CslibFrontier**: `CslibFrontier.Probability.MarkovChain.Basic` (`Cslib.Probability.MarkovChain`) for the DTMC induced by a memoryless scheduler.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2110_08785` across the modules under [`Papers/arxiv_2110_08785/`](Papers/arxiv_2110_08785/):

| Module | Contents |
| :--- | :--- |
| [`MDP.lean`](Papers/arxiv_2110_08785/MDP.lean) | Finite rational MDPs (`def:MDP`), DTMCs, finite/infinite paths, memoryless deterministic schedulers (`def:Scheduler`), cylinder-set path measures via `markovChainLaw`, extremal reachability probabilities $\mathrm{P}_{\max}/\mathrm{P}_{\min}$, and end components / MECs (`def:MEC`). |
| [`Bellman.lean`](Papers/arxiv_2110_08785/Bellman.lean) | Bounded-horizon reachability, fixed-scheduler Bellman equation, Bellman optimality operator, value iteration, attainment of $\mathrm{P}_{\max}/\mathrm{P}_{\min}$ by memoryless schedulers, and least-fixpoint characterization. |
| [`Prob01.lean`](Papers/arxiv_2110_08785/Prob01.lean) | Graph-based zero/one state sets $S_0$ and $S_1$, support-only invariance of $S_0$/$S_1$, unique Bellman fixpoint characterization for $\min$ and (under `NoNonTrivialEC`) for $\max$, and rationality of extremal reachability probabilities. |
| [`MECCollapse.lean`](Papers/arxiv_2110_08785/MECCollapse.lean) | Union and disjointness of MECs, constancy of $\mathrm{P}_{\max}$ on end components, quotient construction `collapseMECs`, reachability preservation (`maxReachProb_collapseMECs`), and elimination of nontrivial end components (`collapseMECs_noNonTrivialEC`). |
| [`FloatingPoint.lean`](Papers/arxiv_2110_08785/FloatingPoint.lean) | IEEE 754 binary floating-point formats (`binary32`, `binary64`, `x87Extended`), finite representable grid, directed and ties-to-even rounding (`roundDown`, `roundUp`, `roundZero`, `roundNearestEven`), single-operation error bound, exact IEEE 754 operations (`fpAdd`, `fpSub`, `fpMul`, `fpDiv`, `fpFMA`), monotonicity, and all Section 3 numerical results. |
| [`IntervalIteration.lean`](Papers/arxiv_2110_08785/IntervalIteration.lean) | Exact rational Jacobi and Gauss–Seidel interval iteration (`alg:II`), monotonicity, soundness invariants, convergence (including after MEC collapse), relative-error stopping condition, repaired midpoint $\varepsilon$-soundness, counterexample to literal `alg:II:Return`, and PCTL reachability model checking. |
| [`SafeRoundingII.lean`](Papers/arxiv_2110_08785/SafeRoundingII.lean) | Safely-rounded interleaved (`SR-III`) and sequential (`SR-SII`, `alg:SII`) interval iteration with separate (x87/SSE) and FMA (AVX-512) kernels, directed-rounded rational probability loading, iterate equivalence (`srSII_eq_srIII`), rounding-mode-instrumented execution traces (`SRHWState`, `srIIIHW`, `srSIIHW`) proving exact `fesetround` switch counts ($2nm$ vs. $2m$), upward-rounded stopping soundness, and interval/PCTL containment invariants. |
| [`SafeRoundingTermination.lean`](Papers/arxiv_2110_08785/SafeRoundingTermination.lean) | Guaranteed finite termination of unit-clamped `SR-SII` and `SR-III`, counterexample to the literal `[l(s_I), l(s_I)]` return in `alg:SII:Return`, and a 7-state `binary64` period-2 oscillation counterexample refuting termination of literal unclamped `SR-SII`. |
| [`ExampleMDP.lean`](Papers/arxiv_2110_08785/ExampleMDP.lean) | Parameterized example MDP $M_n^\gamma$ (`ex:MDP`, `fig:ExampleMDP`), exact reachability probability $\frac{1}{2} + \gamma^{n+2}$, default `binary64` RNE failure on $M_1^{10^{-6}}$, safely-rounded `binary64` validation (returning `.pUnknown`), universal fixed-precision failure, and a 4-state non-DTMC MEC joint non-vacuity witness. |

## Formalized Results

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2110_08785` |
| :--- | :--- |
| §2.1, `def:MDP` (`main.tex:247-258`) | `RatDist`, `MDP`, `MDP.IsDTMC`, `MDP.transitionCount`, `MDP.branchCount` |
| §2.1, `ex:MDP` & `fig:ExampleMDP` (`main.tex:260-309`) | `ExampleState`, `exampleMDP`, `card_exampleState`, `exampleMDP_isDTMC`, `exampleMDP_transitionCount`, `exampleMDP_branchCount` |
| §2.1, Finite/infinite paths (`main.tex:321-329`) | `MDP.FinitePath`, `MDP.finitePathsFrom`, `MDP.InfPath`, `MDP.infPathsFrom` |
| §2.1, `def:Scheduler` & induced DTMC (`main.tex:334-342`) | `MDP.Scheduler`, `MDP.inducedDTMC`, `MDP.inducedMarkovChain`, `MDP.pathMeasure`, `MDP.pathMeasure_eq_markovChainLaw` |
| §2.1, Reachability probabilities (`main.tex:344-350`) | `MDP.schedReachProb`, `MDP.maxReachProb`, `MDP.minReachProb`, `MDP.optReachProb`, `MDP.exists_optimal_scheduler` |
| §2.1, `def:MEC` (`main.tex:352-355`) | `MDP.EndComponent`, `MDP.IsMEC`, `MDP.isMEC_disjoint_or_eq`, `MDP.exists_mec_ge` |
| §2.2, Bellman equations & least fixpoint (`main.tex:390-391`) | `MDP.bellmanOp`, `MDP.optReachProb_bellman`, `MDP.optReachProb_eq_bellmanLfp`, `MDP.optReachProb_le_of_prefixed` |
| §2.2, MEC collapse (`alg:II:MECs`, `main.tex:364-366, 392-394`) | `MDP.collapseMECs`, `MDP.collapseGoal`, `MDP.maxReachProb_collapseMECs`, `MDP.collapseMECs_noNonTrivialEC` |
| §2.2, Graph-based `Prob0`/`Prob1` & unique fixpoint (`alg:II:ZeroOneStates`, `main.tex:367, 395-396`) | `MDP.probZeroStates`, `MDP.probOneStates`, `MDP.probZero_probOne_support_only`, `MDP.minReachProb_unique_fixpoint`, `MDP.maxReachProb_unique_fixpoint_of_noNonTrivialEC`, `MDP.optReachProb_isRat` |
| §2.2, Interval iteration `alg:II` (`main.tex:360-401`) | `MDP.iiLowerJacobi`, `MDP.iiUpperJacobi`, `MDP.iiLowerGS`, `MDP.iiUpperGS`, `MDP.tendsto_iiLowerGS`, `MDP.tendsto_iiUpperGS`, `MDP.tendsto_ii_after_collapseMECs`, `MDP.ii_terminates_gs`, `ii_midpoint_eps_sound`, `alg_ii_literal_return_counterexample` |
| §2.2, PCTL reachability (`main.tex:403-413`) | `PCTLOp`, `MDP.pctlSat`, `MDP.pctlSat_iff_optReachProb`, `PCTLVerdict`, `pctlCheckInterval`, `pctlCheckInterval_true_sound`, `pctlCheckInterval_false_sound`, `MDP.pctl_decided_of_ne` |
| §3, IEEE 754 formats & rounding (`main.tex:419-431, 478-483`) | `ExtVal`, `RoundingMode`, `FloatFormat`, `FloatFormat.binary32`, `FloatFormat.binary64`, `FloatFormat.x87Extended`, `FloatFormat.round`, `FloatFormat.round_error_le_gap`, `FloatFormat.half_isRepresentable`, `FloatFormat.seven_eighths_isRepresentable`, `FloatFormat.one_tenth_not_isRepresentable`, `FloatFormat.roundNearestEven_binary32_one_tenth` |
| §3.1, Exact analysis & default-RNE failure on $M_n^\gamma$ (`main.tex:445-466`) | `exampleMDP_optReachProb`, `exampleMDP_init_prob_gt_half`, `exampleMDP_not_pctlSat_le_half`, `exampleMDP_1_1e6_optReachProb`, `FloatFormat.half_add_1e18_not_isRepresentable_binary64`, `FloatFormat.roundNearestEven_binary64_half_add_1e18`, `example1_binary64_rne_failure` |
| §3.2, Extended precision & universal fixed-precision limit (`main.tex:470-476`) | `FloatFormat.roundNearestEven_x87Extended_half_add_1e18`, `FloatFormat.roundNearestEven_half_add_eq_half_of_lt`, `exampleMDP_universal_fixed_precision_failure` |
| §4, Safe rounding `SR-III` & `SR-SII` (`alg:SII`, `main.tex:541-610, 627`) | `MulAddMode`, `FloatFormat.fpMulAdd`, `FloatFormat.loadProb`, `fpExpect`, `MDP.srIII`, `MDP.srSII`, `MDP.srSII_eq_srIII`, `MDP.SRHWState`, `MDP.srIIIHW`, `MDP.srSIIHW`, `MDP.srIIIHW_toSRState`, `MDP.srSIIHW_toSRState`, `MDP.srIII_fesetround_calls`, `MDP.srIII_fesetround_calls_full`, `MDP.srSII_fesetround_calls`, `MDP.srSII_fesetround_le_srIII`, `MDP.srEpsStop_sound`, `MDP.srSII_sound_invariant`, `MDP.srIII_sound_invariant`, `MDP.srSII_pctl_sound` |
| §4, Termination & literal `alg:SII` repairs (`main.tex:567-598`) | `MDP.srSII_clamped_rep`, `MDP.srSII_clamped_terminates`, `MDP.srIII_clamped_terminates`, `alg_sii_literal_return_counterexample`, `srSII_unclamped_binary64_nontermination` |
| §5, Safe-rounding validation on $M_1^{10^{-6}}$ (`main.tex:639-640`) | `example1_binary64_srSII_unknown` |
| Non-DTMC MEC joint non-vacuity witness | `MECWitnessState`, `mecWitnessMDP`, `mecWitnessMDP_joint_nonvacuity` |

## Formalization Notes

Three minor discrepancies between the literal pseudocode in `main.tex` (`arXiv:2110.08785v1`) and the stated mathematical guarantees were identified during formalization; in each case, the literal form is witnessed by a counterexample under standard Lean axioms and the intended repaired version is proved in full:

1. **Algorithm 1 return expression (`alg:II:Return`, `main.tex:378`).**
   Line 10 of Algorithm 1 prints `\frac{1}{2}(u(s_I) - l(s_I))` (half the interval width) rather than the midpoint `\frac{1}{2}(u(s_I) + l(s_I))`. For an interval $[l, u]$ satisfying $(u - l)/l \le \varepsilon$ and $l \le p \le u$, the literal expression returns a value near $0$ instead of near $p$, violating the relative-error guarantee $p \in [(1 - \varepsilon)\hat{p}, (1 + \varepsilon)\hat{p}]$ stated at `main.tex:400`.
   - **Counterexample**: `Papers.arxiv_2110_08785.alg_ii_literal_return_counterexample` (with $l = 1/2$, $u = 1/2$, $p = 1/2$, $\varepsilon = 1/1000$, where `(u - l) / 2 = 0`).
   - **Repair**: `Papers.arxiv_2110_08785.ii_midpoint_eps_sound` proves that the midpoint `iiMidpoint l u = (l + u) / 2` satisfies $(1 - \varepsilon)\hat{p} \le p \le (1 + \varepsilon)\hat{p}$ (indeed with factor $\varepsilon / 2$).

2. **Algorithm 2 return interval (`alg:SII:Return`, `main.tex:597`).**
   Line 16 of Algorithm 2 prints `[l(s_I), l(s_I)]` (a degenerate singleton at the lower bound) instead of `[l(s_I), u(s_I)]` as stated in the surrounding text (`main.tex:558`). Whenever $l(s_I) < p(s_I)$, the printed interval excludes the true reachability probability.
   - **Counterexample**: `Papers.arxiv_2110_08785.alg_sii_literal_return_counterexample` (and directly on $M_1^{10^{-6}}$ at every iteration `k` in `Papers.arxiv_2110_08785.example1_binary64_srSII_unknown`, where `l_k(s_I) ≤ 1/2 < 1/2 + 10^(-18) = p(s_I)`).
   - **Repair**: `Papers.arxiv_2110_08785.MDP.srSII_sound_invariant` and `Papers.arxiv_2110_08785.MDP.srSII_pctl_sound` establish interval containment and PCTL soundness for the intended interval `[l(s_I), u(s_I)]`.

3. **Termination of unclamped `SR-SII`/`SR-III` (`alg:SII`, `main.tex:567-598`).**
   In literal `alg:SII`, upward-rounded sums in the upper-bound sweep can overshoot $1$ (e.g., three upward-rounded thirds sum to $1 + 2^{-52}$ in IEEE 754 `binary64`), breaking antitonicity of the upper vector $u$. Consequently, unclamped `SR-SII` is not guaranteed to reach a fixpoint (`chg = false`) even on a small DTMC whose transition numerators and denominators are exact in `binary64`.
   - **Counterexample**: `Papers.arxiv_2110_08785.srSII_unclamped_binary64_nontermination` constructs a 7-state DTMC (`Papers.arxiv_2110_08785.nonTermMDP`, with exact reachability probability `1/3` on all transient states) on which literal unclamped `binary64` `SR-SII` enters an infinite period-2 oscillation between `1` and `1 + 2^(-52)` at state `a`, keeping `chg = true` and upward-rounded relative error `≥ 2 > ε` at every iteration `k ≥ 1` for every `ε < 2`.
   - **Repair**: Clamping each upward-rounded upper update to $[0, 1]$ (`clamp = true`, i.e., `min 1 u_new`) preserves soundness (`Papers.arxiv_2110_08785.MDP.srSII_sound_invariant`), restores antitonicity of `u`, and guarantees finite termination (`chg = false`) on every finite MDP and every IEEE 754 `FloatFormat` (`Papers.arxiv_2110_08785.MDP.srSII_clamped_terminates`, `Papers.arxiv_2110_08785.MDP.srIII_clamped_terminates`).

4. **Experimental runtime benchmarks (Section 5, `main.tex:642-1190`).**
   The QVBS performance comparison across 28 C/C# algorithm implementations on four x86-64 machines (I11w, AMDw, I4x, IPx) consists of empirical wall-clock runtime scatter plots rather than mathematical claims; the mathematical validation on $M_1^{10^{-6}}$ opening Section 5 (`main.tex:639-640`) is formalized in `Papers.arxiv_2110_08785.example1_binary64_srSII_unknown`.
