# Decentralized Fictitious Play in Near-Potential Games with Time-Varying Communication Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sarper Aydın, Sina Arefizadeh, and Ceyhun Eksin, *"Decentralized Fictitious Play in Near-Potential Games with Time-Varying Communication Networks"* (`arXiv:2103.09845v1`, `math.OC`).

## Source & Attribution

- **Title**: *Decentralized Fictitious Play in Near-Potential Games with Time-Varying Communication Networks*
- **Author(s)**: Sarper Aydın, Sina Arefizadeh, Ceyhun Eksin
- **Copyright**: Copyright © 2021 Sarper Aydın, Sina Arefizadeh, Ceyhun Eksin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.09845v1 (`arXiv:2103.09845v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Completeness

- Every theoretical definition, assumption, lemma, proposition, theorem, and corollary in the compiled LaTeX source (`{main.tex,my_sections.tex,introduction.tex,appendix.tex}`) is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- Section 5 (`main.tex:470-514`) presents numerical target-assignment simulations (Figure 1, eq. (26)) rather than mathematical theorems; the mathematical framework and convergence guarantees underlying those simulations are covered in full by Sections 2–4 and the Appendix.
- Four minor typographical or index issues in the compiled source (all four accompanied by compiling genuine-carrier counterexamples in [`ErrataExamples.lean`](Papers/arxiv_2103_09845/ErrataExamples.lean)) are documented in [Formalization Notes](#formalization-notes).

## Module Map

- [`PaperLib/Optimization/GameTheory/NearPotentialGame.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GameTheory/NearPotentialGame.lean): Reusable game-theoretic foundations — maximum pairwise difference pseudometric (`GameTheory.maxPairwiseDiff`), near-potential games (`GameTheory.IsNearPotential`), multilinear mixed potential (`GameTheory.mixedPotential`), unilateral payoff/potential deviation bounds (`GameTheory.abs_mixed_unilateral_sub_potential_le`), mixed $\varepsilon$-Nash equilibria (`GameTheory.IsEpsMixedNashEquilibrium`), regret deviation function (`GameTheory.regretDeviationFunction`), and upper hemicontinuity (`GameTheory.upperHemicontinuous_setOf_isEpsMixedNashEquilibrium`).
- [`Papers/arxiv_2103_09845/Defs.lean`](Papers/arxiv_2103_09845/Defs.lean): Mixed strategy profiles on `Convexity.StdSimplex`, $\ell^1$ distances (`stratDist`, `profileDist`), exact/near-potential predicates (`IsPotentialGame`, `IsNearPotentialGame`), empirical frequencies (`IsEmpiricalFrequencySeq`, `IsEmpiricalFrequencySeq.weights_eq_div_sum_Icc`), time-varying communication graphs, Assumptions 1–4 (`HasConnectedPersistentGraph`, `HasBoundedCommInterval`, `HasValidCommWeights`, `HasBoundedPotential`), Decentralized Fictitious Play (`IsDFPTrajectory`), target sets (`approxNashSet`, `potentialLevelSet`, `nonempty_potentialLevelSet`, `openNeighborhood`), and joint satisfiability witness (`exists_nontrivial_dfp_instance`).
- [`Papers/arxiv_2103_09845/AppendixEquilibria.lean`](Papers/arxiv_2103_09845/AppendixEquilibria.lean): Multilinear $\ell^1$ Lipschitz bounds (`abs_mixedPayoff_sub_le`, `abs_mixedPotential_sub_le`, `abs_maxDeviationNeg_sub_le`), Lemma 3 (`approxNash_perturb`), Definition 5 (`IsUpperSemicontinuousCorr`), Lemma 4 (`isUpperSemicontinuousCorr_approxNashSet`, `upperHemicontinuous_approxNashSet`), and Lemma 5 (`exists_rat_potentialLevelSet_subset_openNeighborhood`).
- [`Papers/arxiv_2103_09845/NetworkConsensus.lean`](Papers/arxiv_2103_09845/NetworkConsensus.lean): Backward row-stochastic matrix products, $B$-step persistent-graph reachability lower bounds, geometric tail summation, and Lemma 1 (`profileDist_localEstimate_empiricalFreq_isBigO`, `stratDist_localEstimate_empiricalFreq_isBigO`, `localEstimate_weights_sub_empiricalFreq_isBigO`).
- [`Papers/arxiv_2103_09845/PotentialImprovement.lean`](Papers/arxiv_2103_09845/PotentialImprovement.lean): Closest potential games (`IsClosestPotentialGame`, `IsClosestPotentialGame.nonneg`), multilinear Taylor remainder bound (`abs_mixedPotential_succ_sub_firstOrder_le`), Lemma 2 (`potential_step_lower_bound_quantitative`, `potential_step_lower_bound`), and strict one-step potential improvement (`potential_step_strict_increase_of_not_mem_approxNashSet`).
- [`Papers/arxiv_2103_09845/Convergence.lean`](Papers/arxiv_2103_09845/Convergence.lean): Theorem 1 (`eventually_mem_potentialLevelSet`), Corollary 1 (`distToTarget`, `eventually_mem_openNeighborhood`, `tendsto_infDist_potentialLevelSet`), exact-potential ($\delta = 0$) convergence (`tendsto_infDist_exactPotentialLevelSet`), and strict near-potential ($\delta = 1/4 > 0$) joint satisfiability witness (`exists_nontrivial_closest_potential_dfp_instance`).
- [`Papers/arxiv_2103_09845/ErrataExamples.lean`](Papers/arxiv_2103_09845/ErrataExamples.lean): Compiling counterexamples (`exists_assumption3_self_weight_inconsistency`, `exists_simultaneous_eq6_counterexample`, `exists_existential_delta_trivial_satisfaction`, `exists_lemma3_beta_zero_counterexample`) for the source discrepancies in [Formalization Notes](#formalization-notes).

## Source-to-Lean Correspondence

| Source Reference | Compiled Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 1 (Potential Games, eq. (1)) | `main.tex:142-148` | `IsPotentialGame` |
| Definition 2 (Maximum Pairwise Difference, eq. (2)) | `main.tex:153-160` | `GameTheory.maxPairwiseDiff` |
| Definition 3 (Near-Potential Games) | `main.tex:165-167` | `IsNearPotentialGame`, `IsClosestPotentialGame` |
| Empirical frequency update (eq. (5)) | `main.tex:209-214` | `IsEmpiricalFrequencySeq`, `IsEmpiricalFrequencySeq.sub_weights` |
| Decentralized Fictitious Play (Algorithm 1, eqs. (6)–(7)) | `main.tex:220-254` | `IsDFPTrajectory` |
| Definition 4 (Approximate Nash Equilibrium, eq. (8)) | `main.tex:261-268` | `approxNashSet`, `mem_approxNashSet_iff` |
| Assumption 1 (Connectivity) | `main.tex:276-278` | `HasConnectedPersistentGraph` |
| Assumption 2 (Bounded Communication Interval) | `main.tex:282-284` | `HasBoundedCommInterval` |
| Assumption 3 (Communication Weights) | `main.tex:289-296` | `HasValidCommWeights` |
| Lemma 1 | `main.tex:303-305` | `localEstimate_weights_sub_empiricalFreq_isBigO`, `profileDist_localEstimate_empiricalFreq_isBigO` |
| Assumption 4 (Bounded Potential) | `main.tex:313-315` | `HasBoundedPotential`, `hasBoundedPotential_of_finite` |
| Lemma 2 (eq. (9)) | `main.tex:323-387` | `abs_mixedPotential_succ_sub_firstOrder_le`, `potential_step_lower_bound` |
| Theorem 1 (eq. (18)) | `main.tex:391-441` | `potentialLevelSet`, `eventually_mem_potentialLevelSet` |
| Corollary 1 (eq. (24)) | `main.tex:448-464` | `distToTarget`, `eventually_mem_openNeighborhood`, `tendsto_infDist_potentialLevelSet`, `tendsto_infDist_exactPotentialLevelSet` |
| Deviation function $\psi$ (eq. (27)) | `appendix.tex:15-18` | `maxDeviationNeg` |
| Lemma 3 | `appendix.tex:11-20` | `approxNash_perturb_of_le_div`, `approxNash_perturb` |
| Definition 5 (Upper Semi-continuous Correspondence) | `appendix.tex:25-31` | `IsUpperSemicontinuousCorr` |
| Lemma 4 (eq. (28)) | `appendix.tex:33-48` | `isUpperSemicontinuousCorr_approxNashSet`, `upperHemicontinuous_approxNashSet` |
| Open neighborhood $S_\xi$ (eq. (29)) | `appendix.tex:52-54` | `openNeighborhood` |
| Lemma 5 | `appendix.tex:50-65` | `exists_rat_potentialLevelSet_subset_openNeighborhood` |

## Formalization Notes

Notes on mathematical discrepancies identified while formalizing Sarper Aydın, Sina Arefizadeh, and Ceyhun Eksin, *"Decentralized Fictitious Play in Near-Potential Games with Time-Varying Communication Networks"* (`arXiv:2103.09845v1`, `{main.tex,appendix.tex}`).

### 1. Missing $j \neq i$ Restriction in Assumption 3(i) (`main.tex:292`)

- **Compiled source statement**: Assumption 3 (`main.tex:289-297`) states:
  - *(i)* $w_{jl,t}^i \ge \eta$ for all $l \in \mathcal{N}_{i,t} \cup \{i\}$ and $w_{jl,t}^i = 0$ otherwise;
  - *(ii)* $w_{ii,t}^i = 1$;
  - *(iii)* $\sum_{l \in \mathcal{N}_{i,t} \cup \{i\}} w_{jl,t}^i = 1$ for all $t$.
- **Discrepancy**: Item *(i)* omits the condition $j \neq i$. When $j = i$ and agent $i$ has at least one neighbor $l \in \mathcal{N}_{i,t}$ ($l \neq i$), item *(ii)* forces $w_{ii,t}^i = 1$, item *(i)* forces $w_{il,t}^i \ge \eta > 0$, and item *(iii)* requires $\sum_{k \in \mathcal{N}_{i,t} \cup \{i\}} w_{ik,t}^i = 1$, yielding $1 + \eta \le 1$, which contradicts $\eta > 0$.
- **Counterexample**: Formalized in `Papers.arxiv_2103_09845.exists_assumption3_self_weight_inconsistency` ([`ErrataExamples.lean`](Papers/arxiv_2103_09845/ErrataExamples.lean)), which exhibits a two-node strongly connected graph satisfying Assumptions 1 and 2 ($T_B = 1$) for which no weight tensor satisfies *(i)* without $j \neq i$ together with *(ii)* and *(iii)*.
- **Formalization resolution**: In `HasValidCommWeights` ([`Defs.lean`](Papers/arxiv_2103_09845/Defs.lean)), both branches of clause *(i)* are scoped to $j \neq i$, while for $j = i$ the weights satisfy $w_{il,t}^i = \mathbf{1}_{l = i}$, preserving row stochasticity ($\sum_l w_{jl,t}^i = 1$) for all $(j, i)$.

### 2. Existential Quantification of $\delta > 0$ in Theorem 1 (`main.tex:392`)

- **Compiled source statement**: Theorem 1 (`main.tex:391-396`) states: *"Suppose Assumptions 1–4 hold. Let $\{f_t\}_{t \ge 1}$ be the sequence of empirical frequencies generated by Algorithm 1. Then, for any $\epsilon>0$, there exists a time $T_{\epsilon}$ and $\delta>0$, such that for all $t>T_{\epsilon}$, $f_t \in C_{N\delta+\epsilon}$."*
- **Discrepancy**: Quantifying $\delta > 0$ existentially in the conclusion (and excluding $\delta = 0$ for exact potential games) disconnects $C_{N\delta + \epsilon}$ from the game's near-potential parameter $\delta \ge 0$ in Definition 3 (Near-Potential Games, `main.tex:165-167`): if $\delta > 0$ were existentially quantified in the conclusion, any finite game would satisfy $f_t \in C_{N\delta+\epsilon}$ at all times $t \ge 0$ (even for non-convergent or non-equilibrium profiles outside $C_0$) simply by choosing $\delta$ larger than the payoff span so that $\Delta_{N\delta + \epsilon} = \Delta\mathcal{A}^N$.
- **Counterexample**: Formalized in `Papers.arxiv_2103_09845.exists_existential_delta_trivial_satisfaction` ([`ErrataExamples.lean`](Papers/arxiv_2103_09845/ErrataExamples.lean)), which constructs a two-player exact potential coordination game ($N = 2$, true $\delta = 0$) and a miscoordinated strategy profile $\sigma_{\mathrm{mis}} \notin C_0$ for which $\exists \delta > 0,\, \sigma_{\mathrm{mis}} \in C_{N\delta + \epsilon}$ holds trivially at $\delta = 1$.
- **Formalization resolution**: In `eventually_mem_potentialLevelSet` ([`Convergence.lean`](Papers/arxiv_2103_09845/Convergence.lean)), $\delta \ge 0$ is fixed as the near-potential parameter of the game (`IsClosestPotentialGame u Φ δ`, from which $0 \le \delta$ is derived via `IsClosestPotentialGame.nonneg`), matching the proof (`main.tex:398-441`) and Corollary 1 (`main.tex:448-453`).

### 3. Non-Strict $\beta \ge 0$ in Appendix Lemma 3 (`appendix.tex:12`)

- **Compiled source statement**: Lemma 3 (`appendix.tex:11-13`) states: *"Let $(\sigma',\sigma'') \in \Delta \mathcal{A}^N \times \Delta \mathcal{A}^N$ be mixed joint action profiles such that $|| \sigma'-\sigma''|| \le \xi $, for a small enough $\xi>0$. If $\sigma' \in \Delta_{\alpha}$, then $\sigma'' \in \Delta_{\alpha+\beta}$, where $\Delta_{\alpha}$ and $\Delta_{\alpha+\beta}$ are $\alpha-$NE and $\alpha+\beta-$NE sets with respect to the order given $\alpha\ge 0$ and $\beta \ge 0$."*
- **Discrepancy**: Allowing $\beta = 0$ together with $\xi > 0$ fails in general whenever $\Delta_\alpha$ has non-empty boundary: the proof at `appendix.tex:19` chooses $\xi \le \beta / L_\psi$, which forces $\xi \le 0$ when $\beta = 0$ and contradicts $\xi > 0$.
- **Counterexample**: Formalized in `Papers.arxiv_2103_09845.exists_lemma3_beta_zero_counterexample` ([`ErrataExamples.lean`](Papers/arxiv_2103_09845/ErrataExamples.lean)), which constructs a two-player exact potential coordination game ($N = 2$) where for every $\xi > 0$, the pure Nash equilibrium $\sigma' = (0, 0) \in \Delta_0$ and the perturbed profile $\sigma'' = ((1 - p)\delta_0 + p\delta_1, \delta_0)$ with $p = \min(\xi / 4, 1 / 2) > 0$ satisfy $\mathrm{profileDist}(\sigma', \sigma'') = 2p \le \xi$, while player $0$ gains $p > 0$ by deviating to action $0$, so $\sigma'' \notin \Delta_{0 + 0}$.
- **Formalization resolution**: In `approxNash_perturb` ([`AppendixEquilibria.lean`](Papers/arxiv_2103_09845/AppendixEquilibria.lean)), the slack parameter requires `hβ : 0 < β` (while `approxNash_perturb_of_le_div` holds for arbitrary $\alpha, \beta \in \mathbb{R}$ whenever $\mathrm{profileDist}(\sigma', \sigma'') \le \beta / (2 \sum_{a,i} |u_i(a)| + 1)$).

### 4. Time-Index Slip in the Local Estimate Update Equation (eq. (6), `main.tex:221`)

- **Compiled source statement**: Equation (6) (`main.tex:221`) writes the consensus update of agent $i$'s local estimate of agent $j$'s empirical frequency as $\upsilon_{j,t}^i = \sum_{l \in \mathcal{N}} w_{jl,t}^i \upsilon_{j,t}^l$.
- **Discrepancy**: Using time index $t$ on both sides yields an implicit simultaneous relation rather than an explicit causal recursion; when $\mathcal{E}_t = \emptyset$ on odd steps, the equation reduces to $\upsilon_{j,t}^i = \upsilon_{j,t}^i$, putting no constraint on $\upsilon_{j,t}^i$ and causing Lemma 1 (`main.tex:303-305`) to fail. The text immediately below (`main.tex:229`) defines the best-response argument using the previous-step estimates $\upsilon_{-i,t}^i := \{\upsilon_{j,t-1}^i\}_{j \in \mathcal{N} \setminus i}$, and the consensus dynamics in Arefizadeh–Eksin (2019) likewise use $\upsilon_{j,t-1}^l$ on the right-hand side.
- **Counterexample**: Formalized in `Papers.arxiv_2103_09845.exists_simultaneous_eq6_counterexample` ([`ErrataExamples.lean`](Papers/arxiv_2103_09845/ErrataExamples.lean)), which constructs a two-player exact potential game satisfying Assumptions 1–4 ($T_B = 2$, $\eta = 1/2$), best-response actions, initial equality $\upsilon_{j,0}^i = f_{j,0}$, and the literal simultaneous eq. (6), yet $|\upsilon_{1,t}^0(0) - f_{1,t}(0)| = 1$ at every odd $t$, contradicting Lemma 1.
- **Formalization resolution**: In `IsDFPTrajectory.neighbor_succ` ([`Defs.lean`](Papers/arxiv_2103_09845/Defs.lean)), the update for $j \neq i$ is formalized with the time-lagged recursion $\upsilon_{j,t+1}^i = \sum_{l \in \mathcal{N}} w_{jl,t+1}^i \upsilon_{j,t}^l$ (i.e., replacing $\upsilon_{j,t}^l$ with $\upsilon_{j,t-1}^l$ in eq. (6)), consistent with `main.tex:229` and Arefizadeh–Eksin (2019).
