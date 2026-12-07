# Justifications and a Reconstruction of Parity Game Solving Algorithms (`arXiv:2102.01440v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ruben Lapauw, Maurice Bruynooghe, and Marc Denecker,
*Justifications and a Reconstruction of Parity Game Solving Algorithms* (`arXiv:2102.01440v1`).

Every theorem, lemma, proposition, worked example, and solver correctness proof in this package is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero megatheorem axioms. Two minor discrepancies in the source preprint
(a copy-paste clause in Proposition 2(ii) and an unguarded region-formation line in Algorithm 3)
are documented in `## Formalization Notes` below together with compiling counterexamples and
verified repairs.

## Source & Attribution

- **Title**: *Justifications and a Reconstruction of Parity Game Solving Algorithms*
- **Author(s)**: Ruben Lapauw, Maurice Bruynooghe, Marc Denecker
- **Copyright**: Copyright © 2021 Ruben Lapauw, Maurice Bruynooghe, Marc Denecker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.01440v1 (`arXiv:2102.01440v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph V`, subgraph order `≤`, empty graph `⊥`) for
  parity-game arenas and justification subgraphs.
- `Cslib.Foundations.Data.OmegaSequence.Defs` & `Cslib.Foundations.Data.OmegaSequence.InfOcc`
  (`Cslib.ωSequence`, `Cslib.ωSequence.infOcc`, `frequently_in_finite_type`) for infinite plays and
  infinitely occurring priorities.
- `Mathlib.Logic.Relation` (`Relation.ReflTransGen`) for reachability `J↓_v` and `J↑_v`.
- `Mathlib.Data.ENat.Lattice` (`ENat` / `ℕ∞`) for justification levels `jl_J(v) ∈ ℕ ∪ {+∞}`.
- `Mathlib.Order.PiLex` (`Pi.Lex` / `Lex`) for the lexicographic size order `>_s`.

## Modeling Conventions

- **Priorities**: Priorities are modeled as `priority : V → ℕ` (generalizing the paper's `1..n`
  convention to all natural numbers, including `0`), with `Player.ofPriority n` returning `.even`
  when `n % 2 = 0` and `.odd` otherwise.
- **Finiteness**: Arenas are parameterized over a universe-polymorphic vertex type `V : Type u`
  with `[Finite V]` (or `[Fintype V]` where finite counting/extrema are computed explicitly).
- **Memoryless determinacy**: Rather than assuming Emerson–Jutla (1991) as an external postulate,
  memoryless determinacy for both finite parity games (`ParityGame.exists_solution`) and finite
  parametrized parity games (`ParamParityGame.exists_solution`) is deduced unconditionally from
  Theorem 2 (`Justification.iterate_justify_from_empty_solves`) under standard Lean axioms.
- **Worked Examples 1 and 2**: The PDF figures (`images/game_para_*.pdf`) are not included in the
  staged TeX source; the six-vertex parity game `exampleGame` (`a..f`) is reconstructed directly
  from the textual specifications in `ex:first` (`main.tex:262–288`) and `ex:second`
  (`main.tex:576–584`), matching every stated owner, priority, parameter set, justification level,
  and winning/non-winning play property.

## Modules

All declarations live in `namespace Papers.arxiv_2102_01440` and are re-exported by
[`Papers/arxiv_2102_01440.lean`](Papers/arxiv_2102_01440/):

- [`Defs.lean`](Papers/arxiv_2102_01440/Defs.lean): Section 3 (`sec:ppg`) — parity games, plays, winning strategies,
  solutions, parametrized parity games (PPGs), and the PPG-to-PG reduction.
- [`Justifications.lean`](Papers/arxiv_2102_01440/Justifications.lean): Section 4.0–4.1 — direct justifications,
  justifications, weakly winning and winning justifications, Proposition 1, Theorem 1, update and
  reset operations, and Proposition 2.
- [`JustifyOp.lean`](Papers/arxiv_2102_01440/JustifyOp.lean): Section 4.2–4.3 — reachability, justification levels,
  safe justifications, the `Justify` operation (plus larger-reset-set generalization), Lemmas 1–3,
  size ordering and well-foundedness, Theorem 2, and memoryless determinacy corollaries.
- [`Zielonka.lean`](Papers/arxiv_2102_01440/Zielonka.lean): Section 5 — locality helpers, Algorithm 1 (`alg:fpi`, nested
  fixpoint iteration), and Algorithm 2 (`alg:ZielJust`, Zielonka's algorithm via `Justify`).
- [`PriorityPromotion.lean`](Papers/arxiv_2102_01440/PriorityPromotion.lean): Section 5 — counterexample to literal line
  803 of Algorithm 3 (`alg:Mmprom`), closed-region certification, and the repaired priority
  promotion solver with termination and correctness proofs.
- [`Examples.lean`](Papers/arxiv_2102_01440/Examples.lean): Examples 1 and 2 (`ex:first`, `ex:second`), solver agreement
  on `exampleGame`, and concrete non-degenerate joint witnesses for all headline invariants.

## Source-to-Lean Map

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2102_01440.*`) | Notes |
| :--- | :--- | :--- |
| Parity games & plays (§3, lines 196–215) | `Player`, `ParityGame`, `ParityGame.IsPlay`, `ParityGame.maxInfPriority`, `ParityGame.playWinner`, `ParityGame.eventually_tailSup_eq_maxInfPriority`, `Strategy`, `ParityGame.IsSolution` | Generalizes `Pr` to `ℕ`; matches tail-max limit |
| Def. PPG (`def:ppg`, lines 231–236) | `ParamParityGame`, `ParamParityGame.PPGPlay`, `ParamParityGame.IsSolution`, `ParamParityGame.ofNoParams_isSolution_iff`, `ParamParityGame.ofTotalParams_isSolution` | Faithful |
| PPG-to-PG reduction (§3, lines 244–250) | `ParamParityGame.toParityGame`, `ParamParityGame.isWinningStrategy_iff_liftStrategy`, `ParamParityGame.hasWinningStrategy_iff_toParityGame`, `ParamParityGame.exists_solution` | Proved under standard Lean axioms |
| Example 1 (`ex:first`, lines 275–288) | `exampleGame`, `exampleJust`, `example1_solves_ppg`, `example1_withdraw_d_solutions` | Reconstructed from text |
| Def. direct justification (`def:just_win`, lines 321–329) | `ParityGame.IsDirectJustification`, `ParityGame.WinsBy`, `ParityGame.WinsBy.unique_player`, `ParityGame.exists_winsBy` | Faithful |
| Justifications, weakly winning, winning (§4, lines 330–359) | `Justification`, `Justification.WeaklyWinning`, `Justification.inducedPPG`, `Justification.inducedStrategy`, `Justification.Winning` | Faithful |
| Proposition 1 (`prop:weaklywinning`, lines 344–351) | `Justification.prop_weaklyWinning` | All four parts (i)–(iv) |
| Theorem 1 (lines 360–363) | `Justification.Winning.solves_inducedPPG`, `Justification.Winning.solves_game` | Faithful |
| Operations & Proposition 2 (`prop:operations`, lines 371–409) | `Justification.update`, `Justification.resetSet`, `Justification.ClosedUnderIncoming`, `Justification.prop_operations_i`, `Justification.prop_operations_ii`, `Justification.prop_operations_ii_literal_counterexample`, `Justification.prop_operations_iii` | Repaired (ii); see Formalization Notes |
| Reachability, levels, safety (`def:extdom`, lines 428–453) | `ParityGame.defaultHyp`, `Justification.reaching`, `Justification.reachable`, `Justification.reachableParams`, `Justification.level`, `Justification.djLevel`, `Justification.Safe`, `Justification.emptySafe_safe` | Faithful |
| `Justify` operation (`def:justify`, lines 477–483, 643–644) | `Justification.Executable`, `Justification.justify`, `Justification.justifyWithReset` | Includes larger-reset-set variant |
| Lemma 1 (`theo:safe`, lines 485–525) | `Justification.justify_safe`, `Justification.justifyWithReset_safe` | Faithful |
| Lemma 2 (`theo:monotonic`, lines 527–547) | `Justification.Safe.exists_executable_of_min_priority`, `Justification.Safe.exists_executable` | Faithful |
| Size & order `>_s` (lines 550–561) | `Justification.sizeAt`, `Justification.sizeTuple`, `Justification.sizeLt`, `Justification.sizeLt_iff_lex`, `Justification.sum_sizeTuple_le_card`, `Justification.wf_sizeGt` | Faithful |
| Example 2 (`ex:second`, lines 576–584) | `example2_safety_necessary` | Shows Safety (iii) is necessary |
| Lemma 3 (`theo:size`, lines 586–626) | `Justification.justify_sizeLt`, `Justification.justifyWithReset_sizeLt` | Faithful |
| Theorem 2 (`theo:basic`, lines 628–646) | `Justification.StepPolicy`, `Justification.no_infinite_justify_chain`, `Justification.iterateJustify`, `Justification.iterate_justify_solves`, `Justification.iterate_justify_from_empty_solves`, `ParityGame.exists_solution` | Faithful + memoryless determinacy |
| Algorithm 1 (`alg:fpi`, lines 668–701) | `fixpointPolicy`, `fixpointSolve`, `fixpointSolve_solves` | Faithful |
| Algorithm 2 (`alg:ZielJust`, lines 704–762) | `ZielonkaInv`, `zielonka_subgame_hasMove`, `zielonka`, `zielonkaSolve`, `zielonkaSolve_solves` | Faithful |
| Algorithm 3 (`alg:Mmprom`, lines 764–847) | `promote_literal_empty_subgame_counterexample`, `IsClosedRegion`, `PromoteInv`, `promote_closed_region_spec`, `promote`, `promoteSolve`, `promoteSolve_solves` | Repaired line 803; see Formalization Notes |

## Formalization Notes

1. **Proposition 2(ii) (`prop:operations`, `main.tex:387`, `arXiv:2102.01440v1`)**:
   In the stated second item of Proposition 2, the closing sentence reads *"There are no cycles in
   $J'$ with edges of $dj$."* Because item (ii) applies the reset operation
   $J' = J[u:\emptyset, H_f(u) \mid u \in S]$ rather than inserting $dj$, this closing sentence
   appears to be carried over from item (i): when the node $v$ carrying $dj$ does not belong to
   $S$, any cycle in $J$ using edges of $dj$ outside $S$ remains a cycle in $J'$. This is witnessed
   on a two-node parity game by
   `Papers.arxiv_2102_01440.Justification.prop_operations_ii_literal_counterexample` (proved under
   standard Lean axioms). The proof in `main.tex:400–403` establishes that removing edges from $S$
   introduces no new cycles (every cycle in $J'$ is already a cycle in $J$, and whenever $v \in S$,
   no cycle in $J'$ uses any outgoing edge of $v$); this repaired statement is proved in
   `Papers.arxiv_2102_01440.Justification.prop_operations_ii` and suffices for all downstream
   results (in particular Lemma 1 / `theo:safe`).

2. **Algorithm 3 (`alg:Mmprom`, `main.tex:803`, `arXiv:2102.01440v1`)**:
   In the recursive procedure `Promote(V_SG, J)`, line 803 forms the region
   $R_p \leftarrow \{v \in V_{SG} \mid \mathrm{jl}(v) \ge p\}$ immediately after the `while` loop
   justifying nodes for $\alpha = p \bmod 2$ at level $\ge p$. When a previous deeper recursive
   call closed a region for $\bar{\alpha}$ and returned to level $p$ (or left an $\bar{\alpha}$-won
   dominion with level $+\infty$ inside $V_{SG}$), $V_{SG}$ can contain nodes $w$ with
   $H(w) = \bar{\alpha}$ and $\mathrm{jl}(w) > p$. On the concrete four-node parity game
   constructed in `Papers.arxiv_2102_01440.promote_literal_empty_subgame_counterexample` (proved
   under standard Lean axioms), a safe justification $J_3$ satisfies all entry invariants of
   `Promote` at top priority $p = 4$ ($\alpha = 0$) with no node justifiable for $\alpha = 0$ at
   level $\ge 4$, yet $\{v \in V \mid \mathrm{jl}(v) \ge 4\} = V$ absorbs an Odd dominion of level
   $+\infty$ while leaving a priority-$4$ node unjustified — so $V_{SSG} = V \setminus R_4 = \emptyset$
   and $R_4$ is not a closed $4$-region. Before partitioning $V_{SG}$, the repaired procedure
   `Papers.arxiv_2102_01440.promote` checks for any node in $V_{SG}$ already having
   $H(v) = \bar{\alpha}$ and $\mathrm{jl}(v) \ge p + 1$ (or justifiable for $\bar{\alpha}$ at level
   $\ge p + 1$), returning upward to its promotion level $> p$. With this guard, every node of
   $R_p$ has winner $\alpha$, `Papers.arxiv_2102_01440.promote_closed_region_spec` certifies the
   closedness condition of line 833 whenever all priority-$p$ nodes are justified, $V_{SSG}$ is
   nonempty with maximum priority $< p$ whenever $R_p$ is open, and
   `Papers.arxiv_2102_01440.promoteSolve_solves` establishes termination and soundness on every
   finite parity game.
