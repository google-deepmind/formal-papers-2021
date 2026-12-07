# Formalization of `arXiv:2106.00212`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on extremal digraphs containing at most $t$ walks of length $k$ with the same endpoints*
- **Author(s)**: Zhenhua Lyu
- **Copyright**: Copyright © 2022 Zhenhua Lyu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00212 (`arXiv:2106.00212v1`); DOI: https://doi.org/10.1007/s00373-021-02449-9; *Graphs and Combinatorics* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Zhenhua Lyu's paper on Turán-type extremal problems for finite simple
digraphs (allowing loops, disallowing multiple arcs) avoiding the family $\mathscr{F}_{k, t+1}$ of
digraphs formed by $t + 1$ distinct directed walks of length $k$ sharing both their initial vertex
and their terminal vertex.

Every compiled definition, lemma, theorem, and remark in `main.tex`
is formalized inside `namespace Papers.arxiv_2106_00212` on canonical `Digraph` carriers from
`PaperLib.Combinatorics.Digraph` and `SimpleGraph.turanNumber` / `SimpleGraph.turanGraph` from
`Mathlib`, proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2106_00212.lean` | Top-level umbrella re-exporting all modules below. |
| `Papers/arxiv_2106_00212/Defs.lean` | Fixed-length walk counting (`walkCount`), `IsWalkFamilyFree`, subgraph-exclusion equivalence (`isWalkFamilyFree_iff_no_injective_hom`), `walkExtremalNumber`, `IsWalkExtremal`, `incidentDegree`, `loopCount`, and the arc-degree identity `(\ref{e11})`. |
| `Papers/arxiv_2106_00212/ExtremalDefs.lean` | Transitive tournaments (`IsTransTournament`), threshold `walkTransThreshold` ($z(t)$), balanced blow-ups of $TT_k$ (`IsBalancedBlowupTT`), canonical Turán digraphs (`turanDigraph`), `WalkExtremalConjecture` (Conjecture `\ref{c1}`), and `aHalf t` ($\lceil\sqrt{2t + 9/4} + 1/2\rceil$). |
| `Papers/arxiv_2106_00212/CycleWalkBounds.lean` | Lemmas `\ref{le12}` (joint directed cycles), `\ref{le1}` (arc-connected directed cycles), `\ref{le3}` (tournament transitivity vs. directed girth $\le 3$), and `\ref{le5}` ($d(u) \le |\mathcal{V}|$). |
| `Papers/arxiv_2106_00212/CycleTournament.lean` | Lemma `\ref{le13}` (disjoint cycle joined to a tournament of size $\ge 2\lceil\sqrt{2t+9/4}+1/2\rceil + 1$) and its sharpened $2\,\mathrm{aHalf}(t)$ form. |
| `Papers/arxiv_2106_00212/CycleTournamentSmall.lean` | Small-parameter ($t = 1$) cycle-and-tournament obstructions used for $z(1) = 4$ and the $t = 1$ branch of Theorem `\ref{th3}`. |
| `Papers/arxiv_2106_00212/MainBound.lean` | Exact extremal number `(\ref{e2})`, Theorem `\ref{th1}` ($z(t) \le \max\{2t+1, 2\lceil\sqrt{2t+9/4}+1/2\rceil + 3\}$), Huang–Zhan's $z(1) = 4$, Theorem `\ref{th2}` ($k \ge n - 1 \ge 6t + 1$), and non-vacuity witness `exists_fin_ten_extremal_t_two`. |
| `Papers/arxiv_2106_00212/LargeOrderBase.lean` | Turán-number recurrences and balanced blow-up criteria for strict $k$-colorings at the base order $n_0 = k + 5 + \lfloor\log_2 t\rfloor$. |
| `Papers/arxiv_2106_00212/LargeOrderAcyclic.lean` | Proof that every $\mathscr{F}_{k, t+1}$-free digraph of base order $n_0 = k + 5 + \lfloor\log_2 t\rfloor$ with at least $\mathrm{turanNumber}(n_0, k)$ arcs is acyclic and hence a balanced blow-up of $TT_k$. |
| `Papers/arxiv_2106_00212/LargeOrder.lean` | Induction on $n \ge k + 5 + \lfloor\log_2 t\rfloor$ establishing Theorem `\ref{th3}` ($k \ge 6t + 1$), the paper's improved bound $k \ge \max\{2t+1, 2\lceil\sqrt{2t+9/4}+1/2\rceil + 3\}$, and non-vacuity witness `exists_fin_fifteen_extremal_large_t_two`. |

## Main Results

- **Theorem `\ref{th2}`** (`MainBound.lean`):
  `isWalkExtremal_iff_isTransTournament_of_six_mul_add_one` and `walkTransThreshold_le_six_mul_add_one`
  ($z(t) \le 6t + 1$, and for $k \ge n - 1 \ge 6t + 1$, $D \in EX(n, \mathscr{F}_{k, t+1})$ iff $D$
  is a transitive tournament).
- **Exact small case $z(1) = 4$** (`MainBound.lean`): `walkTransThreshold_one_eq_four`.
- **Theorem `\ref{th1}`** (`MainBound.lean`): `walkTransThreshold_le_max`, proving
  $z(t) \le \max\{2t + 1, 2\lceil\sqrt{2t + 9/4} + 1/2\rceil + 3\}$ for all $t \ge 1$, together with
  `walkExtremalNumber_eq_choose_two` (`\ref{e2}`).
- **Theorem `\ref{th3}` & sharpened large-order theorem** (`LargeOrder.lean`):
  `isWalkExtremal_iff_isBalancedBlowupTT_of_six_mul_add_one` ($k \ge 6t + 1$) and
  `isWalkExtremal_iff_isBalancedBlowupTT_of_max`
  ($k \ge \max\{2t + 1, 2\lceil\sqrt{2t + 9/4} + 1/2\rceil + 3\}$) for all
  $n \ge k + 5 + \lfloor\log_2 t\rfloor$, together with `walkExtremalNumber_eq_turanNumber_large`.
- **Conjecture `\ref{c1}`** (`ExtremalDefs.lean`): formalized as the `Prop` definitions
  `WalkExtremalConjectureAt` and `WalkExtremalConjecture` (stated faithfully, never assumed as an
  axiom).
- **Lemmas `\ref{le12}`, `\ref{le1}`, `\ref{le3}`, `\ref{le5}`, `\ref{le13}`**: proved in
  `CycleWalkBounds.lean` and `CycleTournament.lean`.

## Scope

- Uncompiled source passages inside `\iffalse...\fi` (lines 142–155 of `main.tex`) and `%`-commented
  draft text (lines 213–231, before `\begin{thebibliography}`) are excluded.
