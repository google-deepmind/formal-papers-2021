# Social Distancing, Gathering, Search Games: Mobile Agents on Simple Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Steve Alpern and Li Zeng, *Social Distancing, Gathering, Search Games: Mobile Agents on Simple Networks* (`arXiv:2111.05958v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All discrepancies below refer strictly to the compiled source `name.tex` (`arXiv:2111.05958v1`). Each item is paired with a compiling counterexample on the genuine mathematical objects in `namespace Papers.arxiv_2111_05958` and the corresponding exact amended theorem.

### 1. Section 2.2, Equation `(3)` (`name.tex` line 334): extra `J_n` factor in definition of `F`

In Equation (2) (line 331), the paper writes `t = F J_n`, and immediately in Equation (3) (line 334) writes `F = (I_N - B)^{-1} J_n`, duplicating the column vector `J_n` in the definition of the fundamental matrix `F = (I_N - B)^{-1}` (used without `J_n` from Section 3.1 Equation (5) onward). We formalize the genuine inverse relation as `fundamentalMatrix_mulVec_ones` (`t = (1 - B)⁻¹ *ᵥ 1`) and `meanSetHittingTime_eq_of_submatrix` in `Papers/arxiv_2111_05958/Model/Absorbing.lean`.

### 2. Section 3.2 (`name.tex` lines 500–502): State 1 vs. State 2 label swap on `C_4`

In the common-LRW discussion on `C_4` (lines 500–502), the text states:

> "If we start at state 2 (two at a node), then it turns out that the random walk (`p = 0`) is optimal, with (as shown above) an absorption time of `4`."

Here "(two at a node)" identifies State 1 (`cnD2State 4 x = 0`), where `p = 0` is indeed optimal (`cn4_commonLRW_state1_le`): the genuine Markov chain mean hitting time on `C_4` from State 1 at `p = 0` is `2` (since State 2 is never entered and absorption occurs with probability `1 / 2` per step; in Lean `cn4Time1 0 0 = 0` by `0 / 0`), whereas `4 = lim_{p → 0⁺} 4 / (1 - p²)` is the discontinuous right-hand limit of the `p ∈ (0, 1)` formula (`4 < cn4Time1 p p` for all `p ∈ (0, 1)`). By contrast, starting from State 2 (`cnD2State 4 x = 1`, adjacent agents), a pure random walk remains trapped forever in State 2 (`cn4_randomWalk_state2_closed_top`), as the very next sentence notes.

### 3. Section 4.2 (`name.tex` lines 692–694): missing 1-step absorption term in recursive equations

In explaining the recursive solution of Equations (1) for sticky gathering on `C_3`, lines 692–694 write:

`t_2 = b_{2,2}(1 + t_2)` and `t_3 = b_{3,2}(1 + t_2) + b_{3,3}(1 + t_3)`,

omitting the 1-step cost contributed by direct transitions to the absorbing state (`1 - b_{2,2}` and `1 - b_{3,2} - b_{3,3}`, respectively). At `p = 0`, `c3GatheringTime2 0 = 4`, whereas `b_{2,2}(0) (1 + t_2(0)) = (3 / 4)(1 + 4) = 15 / 4 ≠ 4` (`c3Gathering_recursive_eqs_source_counterexample` in `Papers/arxiv_2111_05958/CycleC3/DistancingGathering.lean`). The corrected equations `t_2 = 1 + b_{2,2} t_2` and `t_3 = 1 + b_{3,2} t_2 + b_{3,3} t_3` are proved in `c3Gathering_recursive_eqs`.

### 4. Sections 4.3 and 4.4 (`name.tex` lines 754–863, 936–956, Proposition 4): printed matrix `B` and `C_3` search equilibria

In Section 4.3, three entries of the printed `2 × 2` matrix `B` (`paperSearchMatrix`, lines 754–770) differ from the exact lumped transition probabilities of `searchKernel s s h = multiAgentKernel (cycleGraph 3) ![s, s, h]` (`generalSearchMatrix s s h`, verified via `searchKernel_lumpable_generalSearchMatrix` in `Papers/arxiv_2111_05958/CycleC3/TeamSearch.lean`):

- Entry `(0, 1)` (`B_{1,2}`) prints `(1 / 4) h' s'^2 + (1 / 4) h' s s' + h s s'`, omitting one `(1 / 4) h' s s'` term (at `(h, s) = (1 / 3, 1 / 5)`, `14 / 75 ≠ 16 / 75`, witnessed by `searchKernel_lumped_zero_one_ne_paperSearchMatrix`).
- Entry `(1, 0)` (`B_{2,1}`) prints an extra `+(1 / 4) h s'^2` term (at `(h, s) = (1 / 3, 1 / 5)`, `20 / 75 ≠ 16 / 75`, witnessed by `searchKernel_lumped_one_zero_ne_paperSearchMatrix`).
- Entry `(1, 1)` (`B_{2,2}`) prints `(1 / 2) h' s'^2` in place of `(3 / 8) h' s'^2` (at `(h, s) = (1 / 3, 1 / 5)`, `22 / 75 ≠ 18 / 75`, witnessed by `searchKernel_lumped_one_one_ne_paperSearchMatrix`).

Because of those three arithmetic discrepancies in `B`:

- In **Section 4.3** (team search), the true expected capture time `teamCaptureTime s s h` (`trueTeamCaptureReal h s`) is independent of `h` at `s = 1 / 3` (equal to `4 / 5`, `teamCaptureTime_searcher_one_third`) and has a unique zero-sum saddle point at the loop-random-walk profile `(h*, s*) = (1 / 3, 1 / 3)` (`isTeamSearchSaddlePoint_iff`), rather than `(h*, s*) ≈ (0.5097, 0.2797)` with value `V ≈ 0.8390`.
- In **Section 4.4** (**Proposition 4**, lines 936–956), line 936 begins with the accurate remark that `s* = 1 / 3` gives the loop-random walk, but lines 939 and 950–956 substitute the quintic root `s* ≈ 0.2797` (written `0.2791` / `0.278`) of `14 - 15s - 117s^2 - 33s^3 - 5s^4 + 60s^5 = 0` (`paperSearchQuintic`, derived from `T_paper(0, s) = T_paper(1, s)` using `B_paper`, written `T(s, 0) = T(s, 1)` on line 837). Every root `s ∈ [0, 1]` of `paperSearchQuintic` satisfies `s < 1 / 3`, giving the hider a strict improvement at `h' = 0` over `h = 1 / 3`, so `(s, 1 / 3)` is not a searcher-symmetric Nash equilibrium (`not_isSymmetricCompSearchNash_of_paperSearchQuintic_eq_zero` in `Papers/arxiv_2111_05958/CycleC3/CompetitiveSearch.lean`). The true unique searcher-symmetric Nash equilibrium on `C_3` is `(r, h) = (1 / 3, 1 / 3)` (`c3_compSearch_symmetric_nash_iff`).

### 5. Section 5.1 (`name.tex` lines 1020–1024): `d` vs. `e` letter label swap on `C_5`

Line 1020 explicitly specifies `"state 1 is (1, 1)"`, and Table 1 (lines 1106–1107) pairs `#1` with `(1, 1)` (`p̄ = 0.301, t̄₁ = 7.914`) and `#2` with `(1, 2)` (`p̄ = 0.262, t̄₂ = 8.183`), matching the sticky-walk transition matrix `B` printed in lines 1037–1049 (`c5GatheringMatrix`, whose row `0` is `(1, 1)` and row `1` is `(1, 2)`). In lines 1021–1024, the letter glossary writes `d = (1, 1), e = (1, 2)` and then lists the matrix rows in the reversed letter order `e(1), d(2)`. Our formalization (`c5TriState` and `c5GatheringMatrix` in `Papers/arxiv_2111_05958/CycleC5/Gathering.lean`) consistently assigns index `0` to `(1, 1)` and index `1` to `(1, 2)`, matching line 1020, matrix `B`, and Table 1 (`stickyLRWKernel_c5_lumpable`).

### 6. Section 5.2 (`name.tex` line 1193): `13 / 25` vs. `12 / 25` initially dispersed probability on `C_5`

Line 1193 states: `"there is already a high probability (13/25) that they are dispersed, in which case the dispersal time is 0."` Out of the `5^3 = 125` configurations on `C_5`, the three non-dispersed states `S₁ = (0, 0)`, `S₂ = (0, 1)`, and `S₃ = (0, 2)` have exact counts `5 + 30 + 30 = 65` (`card_c5_not_sociallyDistanced_one`, probability `13 / 25`), leaving `60` initially socially distanced configurations (`card_c5_sociallyDistanced_one`, probability `12 / 25`). Consequently, the random-start expected dispersal time is `(1 / 25) t₁ + (6 / 25) t₂ + (6 / 25) t₃` (`c5Distancing_uniform_meanSetHittingTime` in `Papers/arxiv_2111_05958/CycleC5/Distancing.lean`).

## Source & Attribution

- **Title**: *Social Distancing, Gathering, Search Games: Mobile Agents on Simple Networks*
- **Author(s)**: Steve Alpern, Li Zeng
- **Copyright**: Copyright © 2021 Steve Alpern, Li Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05958 (`arXiv:2111.05958v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, intermediate lemmas, propositions, and theorems in Sections 2 through 6 of `arXiv:2111.05958v1` are formalized in `namespace Papers.arxiv_2111_05958` under **standard Lean axioms** with zero `sorry` or extra axioms.

- **Exact and corrected statements**: Every analytical calculation is bridged directly to the genuine multi-agent Markov kernels on `SimpleGraph.cycleGraph n` and `SimpleGraph.pathGraph 3` using `ProbabilityTheory.Kernel.meanSetHittingTime` and `expectedAbsorptionPayoff`. Where the compiled preprint contains mathematical slips (see `## Formalization Notes`), the formalization proves both a compiling counterexample to the printed statement and the exact amended theorem under the genuine Markov chain.
- **Empirical / numerical section boundary**: Sections 7.1 and 7.2 present 5,000-trial Monte Carlo simulation plots for `D = 2` social distancing on `k × k` grids `GR_k` and line graphs `L_n` (and Section 8 summarizes conclusions and open directions). No formal mathematical theorems appear in Sections 7–8. For Tables 1 and 2 in Section 5, certified Bernstein-polynomial optimality intervals verify the printed three-decimal-place optimal laziness values (`±0.001`) alongside the exact rational optimum `t₄(1 / 5) = 25 / 4` in Table 1.

## Module Map

| Module | Source Section(s) | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2111_05958.lean` | All mathematical sections | Root umbrella module re-exporting all submodules |
| `Papers/arxiv_2111_05958/Model/Basic.lean` | Section 2.1, Section 2.2 (Definition 1) | Single-agent `lazyRandomWalkKernel`, loop-random walk (`lrwStepProb_loopRandomWalk`), `nodePopulation`, `IsSociallyDistanced`, `IsGathered`, `C_5` (`m = 3, D = 2`) benchmark, `multiAgentKernel`, `commonLRWKernel`, `popDependentKernel`, and coalescing `stickyLRWKernel` |
| `Papers/arxiv_2111_05958/Model/Absorbing.lean` | Section 2.2 (Equations (1)–(3)) | Fundamental-matrix identity `fundamentalMatrix_mulVec_ones`, `meanSetHittingTime_eq_of_submatrix`, `CanExit` strong-lumpability theorem `meanSetHittingTime_eq_of_lumped`, closed traps `meanSetHittingTime_eq_top_of_closed`, and `expectedAbsorptionPayoff` harmonic/lumped characterizations |
| `Papers/arxiv_2111_05958/Model.lean` | Section 2 | Convenience re-export of `Model.Basic` and `Model.Absorbing` |
| `Papers/arxiv_2111_05958/CycleCnD2.lean` | Section 3 (3.1 & 3.2) | Two-agent `D = 2` social distancing on `C_n` (`n ≥ 4`): `n ≥ 5` population-dependent optimum `(0, (√33 - 5)/2)` and common-LRW optimum `1 / 5` (`25 / 8`), plus `C_4` random-walk trap `cn4_randomWalk_state2_closed_top`, population-dependent `(0, 1 / 2)`, and cubic root `cn4CommonOptP` |
| `Papers/arxiv_2111_05958/CycleC3/DistancingGathering.lean` | Sections 4.1–4.2 (Propositions 2 & 3) | Three agents on `C_3`: unique loop-random-walk optimality `p = 1 / 3` for social distancing (`9 / 2`) and sticky gathering (`3` and `27 / 7`), corrected recursive equations, and count-dependent intervention optimality |
| `Papers/arxiv_2111_05958/CycleC3/TeamSearch.lean` | Section 4.3 | Two-searcher team vs. hider on `C_3`: exact `2 × 2` lumped matrix `generalSearchMatrix`, `teamCaptureTime`, value `4 / 5`, and unique zero-sum saddle point `(h, s) = (1 / 3, 1 / 3)` |
| `Papers/arxiv_2111_05958/CycleC3/CompetitiveSearch.lean` | Section 4.4 (Proposition 4) | Competitive search game on `C_3`: one-step capture probability `W(s, h)`, `searcher2Payoff`, non-equilibrium proof for `paperSearchQuintic` roots, and unique searcher-symmetric Nash equilibrium `(r, h) = (1 / 3, 1 / 3)` |
| `Papers/arxiv_2111_05958/CycleC5/Gathering.lean` | Section 5, Section 5.1 (Table 1) | Cyclic arc-distance classification `c5TriState` (`(30, 30, 30, 30, 5)` of `125`), sticky gathering matrix `c5GatheringMatrix`, exact times `t₁, …, t₄`, `25 / 4` exact global minimum of `t₄` at `1 / 5`, and Bernstein-certified Table 1 optimality intervals |
| `Papers/arxiv_2111_05958/CycleC5/Distancing.lean` | Section 5.2 (Table 2) | Social distancing (`m = 3, D = 1`) on `C_5`: `c5DistState` (`(5, 30, 30, 60)` of `125`), `c5DistancingMatrix`, exact times `t₁, t₂, t₃` and random-start formula, plus Bernstein-certified Table 2 optimality intervals |
| `Papers/arxiv_2111_05958/FirstToDisperseLine.lean` | Section 6 (6.1–6.2, Lemmas 5–6, Theorem 7) | First-to-disperse game `G_1(n)` on `L_n`: `n = 2` symmetric equilibrium iff `p ∈ (0, 1)` (payoff `1 / 2`), and `n = 3` non-existence of symmetric pure-strategy Nash equilibria (modified payoff `M(q, p)` and `67 / 189` at `(0, 1 / 2, 1 / 2)`) |
