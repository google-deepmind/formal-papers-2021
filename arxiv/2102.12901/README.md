# Pointless Proofs of the Menger and Rothberger Games (`arXiv:2102.12901`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Renan Maneli Mezabarba's paper *"Pointless proofs of the Menger and Rothberger games"* (`arXiv:2102.12901`), covering all definitions, theorems, propositions, lemmas, and examples in the compiled manuscript (`lattices.tex`), together with the classical topological Hurewicz and Pawlikowski corollaries on open-set lattices and compiling counterexamples and sharp repairs documented under [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: Pointless proofs of the Menger and Rothberger games
- **Author**: Renan Maneli Mezabarba (listed as R. M. Mezabarba in `lattices.tex` and Renan Maneli Mezabarba in arXiv metadata)
- **Copyright**: Copyright © 2021 Renan Maneli Mezabarba (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2102.12901> (`arXiv:2102.12901v2`, submitted `2021-02-25`, updated `2021-03-14`, `arXiv math.GN`; local source bundle consists of `lattices.tex` and `lattices.bbl`, with provenance metadata recorded in `formalization.yaml`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties or conditions of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Modification / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the original preprint by translating its definitions, theorems, and proofs into Lean 4 (including explicit sharp repairs and compiling counterexamples documented under `## Formalization Notes`). No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

Covers every definition, lemma, proposition, theorem, and example in Sections 1–3 of `lattices.tex` (up to `\end{document}`), as well as the classical topological Hurewicz and Pawlikowski theorems for arbitrary topological spaces via `TopologicalSpace.Opens X` and Scheepers selection principles. Minor missing hypotheses in four intermediate statements and boundary cases are documented collegially with compiling counterexamples and sharp repaired theorems under [Formalization Notes](#formalization-notes).

## Formalization Notes

When formalizing `lattices.tex` (`arXiv:2102.12901`, `2021-02-25`), four statements were found to require minor additional hypotheses on boundary cases. Each unguarded statement is refuted by a compiling counterexample on a genuine lattice carrier in `Papers.arxiv_2102_12901` (under standard Lean axioms only), and the sharp repaired statements—together with all downstream theorems—are proved in full:

1. **Section 1, Starting-Element Join Remark (`lattices.tex`, line 171):**
   - *Manuscript statement*: When reducing a Player I strategy in $\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_p, \mathsf{V}_p)$ to a nice strategy, the manuscript notes that an answer $A = \{a_n : n \in \omega\} \in \mathsf{V}_p$ to an element $a \in \mathbb{P}$ chosen by Player II can be assumed to satisfy $a_0 = a$ by replacing $A$ with $\{a \vee a_n : n \in \omega\} \in \mathsf{V}_p$.
   - *Clarification*: Taking $a \vee a_n$ yields $a \vee a_0$ at index $0$, which equals $a$ only when $a_0 \le a$; in general $a \vee a_0 \ne a$ (and $a$ need not belong to $\{a \vee a_n : n \in \omega\}$).
   - *Counterexample & repair*: `Papers.arxiv_2102_12901.exists_sup_zero_ne_left` exhibits `p = 2`, `a = 1`, and `f _ = 2` in `Fin 3`, where `a < p`, `Set.range f ∈ Order.supCovers p`, and `Set.range (fun n ↦ a ⊔ f n) ∈ Order.supCovers p`, yet `a ⊔ f 0 = 2 ≠ 1 = a`. Prepending `a` explicitly at index `0` (`A' 0 = a` and `A' (n + 1) = a ⊔ a_n`) and extracting a strictly increasing subsequence when `a < p` yields the full proof of Theorem 1.1 (`Papers.arxiv_2102_12901.hasFinSelection_supCovers_iff_not_hasWinningFinStrategyOne`, ``).

2. **Section 1, Tail-Set Lemma (`lattices.tex`, lines 178–180 and 192):**
   - *Manuscript statement*: For any nice strategy $\sigma = \{A_s : s \in \omega^{<\omega}\}$ for Player I (where each $A_s \in \mathsf{V}_p$ is countable and nondecreasing with $a_{s^\frown m, 0} = a_{s, m}$), each level $B_{n+1} = \bigcup_{s \in \omega^n} A_s$ is a tail set with respect to $p$.
   - *Clarification*: If node sequences $A_s$ are merely nondecreasing (`Papers.arxiv_2102_12901.IsNiceLatticeTree`) rather than strictly increasing (`Papers.arxiv_2102_12901.IsStrictNiceLatticeTree`), then $B_1$ can be finite (for instance $A_s = \{p\}$), making $\emptyset$ a cofinite subset of $B_1$ whose infimum either fails to exist (in an unbounded lattice such as $\mathbb{Z}$) or exceeds $p$ (in `Fin 3` with $p = 1$, where $\inf \emptyset = 2 \not\le 1$). Even at $p = \top$ with $B_2$ infinite and restricting to nonempty cofinite subsets $B \subseteq B_2$, a stabilizing child sequence $A_{\langle 0 \rangle} = \{\{0\}, \mathbb{N}\}$ in $\mathcal{P}(\mathbb{N})$ permits $B = B_2 \setminus \{\{0\}, \mathbb{N}\}$ to be disjoint from $A_{\langle 0 \rangle}$, so $m_0 = \min \{n : b_n^0 \in B\}$ in line 192 is undefined.
   - *Counterexamples & repair*:
     - `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_not_isTailSet_fin_three` and `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_not_isTailSet_niceTreeLevel` (on `Fin 3` at `p = 1`),
     - `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_not_isTailSet_int` (on `ℤ` at `p = 0`),
     - `Papers.arxiv_2102_12901.exists_isNiceLatticeTree_cofinite_disjoint_child_nat` (on `Set ℕ` at `p = ⊤`).
     Requiring each node sequence to be strictly monotone (`Papers.arxiv_2102_12901.IsStrictNiceLatticeTree`), which holds after separating the `IsBot p` and finite-stage-win cases in Theorem 1.1, makes every level and child sequence infinite and yields `Papers.arxiv_2102_12901.isTailSet_niceTreeLevel` for all `n : ℕ`, completing Theorem 1.1 (``).

3. **Section 2, Finite-Subset Selection Lemma (`lattices.tex`, lines 242–244):**
   - *Manuscript statement*: In a pre-Pawlikowski lattice $\mathbb{P}$ satisfying $\mathsf{S}_1(\mathsf{V}_1, \mathsf{V}_1)$, if $(F_n)_{n \in \omega}$ is a sequence of finite subsets of $\mathbb{P}$ such that $\{n \in \omega : \sup F_n \not\le p\}$ is infinite for every $p \in \mathbb{P} \setminus \{1\}$, then there exist $f_n \in F_n$ for all $n \in \omega$ with $\sup_{n \in \omega} f_n = 1$.
   - *Clarification*: Finitely many sets $F_n$ may be empty (which occurs when $(F_n)$ arises as a Player II play in $\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_1, \mathsf{V}_1)$ from Proposition ``), whereas the proof's final step (*"pick arbitrary $f_n \in F_n$ for the remaining $n$'s"*) requires each $F_n$ to be inhabited.
   - *Counterexample & repairs*: `Papers.arxiv_2102_12901.exists_empty_finset_seq_counterexample_bool` and `Papers.arxiv_2102_12901.exists_frequently_not_le_not_exists_mem` exhibit `Bool` with `F 0 = ∅` and `F (n + 1) = {true}`. Adding `∀ n, (F n).Nonempty` gives `Papers.arxiv_2102_12901.exists_mem_range_supCovers_top_of_frequently_not_le` (and `Papers.arxiv_2102_12901.exists_mem_range_supCovers_of_isPrePawlikowski`), while without nonemptiness `Papers.arxiv_2102_12901.exists_strictMono_mem_supCovers_top_of_frequently_not_le` selects along a strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$, which suffices to prove Theorem 2.4 (`Papers.arxiv_2102_12901.not_hasWinningSingleStrategyOne_supCovers_top`, ``).

4. **Section 3, Bounded Selection Equivalence (`lattices.tex`, lines 282–288):**
   - *Manuscript statement*: For a Pawlikowski lattice $\mathbb{P}$ and a function $f \colon \omega \to \omega$, $\mathsf{S}_1(\mathsf{V}_1, \mathsf{V}_1)$ holds if and only if for every sequence $(A_n)_{n \in \omega}$ in $\mathsf{V}_1$ there exist finite subsets $B_n \in [A_n]^{< f(n) + 1}$ with $\bigcup_{n \in \omega} B_n \in \mathsf{V}_1$.
   - *Clarification*: Since $0 \in \omega$, a function $f \colon \omega \to \omega$ may vanish at all or all sufficiently large indices, forcing $B_n = \emptyset$ and breaking `(1) → (2)`; furthermore, in the degenerate one-element lattice ($\bot = \top$), $\emptyset \in \mathsf{V}_1$ makes `(2)` hold trivially via $B_n = \emptyset$ while `(1)` fails, breaking `(2) → (1)`. (In the cited García-Ferreira–Tamariz-Mascarúa Lemma 3.12, functions take positive integer values and spaces are nonempty.)
   - *Counterexamples & repairs*:
     - `Papers.arxiv_2102_12901.exists_pawlikowski_s1_not_bounded_selection` exhibits `Fin 2 → Bool` where `(1)` holds and `(2)` fails whenever `f 0 ≤ 1 ∧ ∀ n, f (n + 1) = 0` (in particular `f = 0`).
     - `Papers.arxiv_2102_12901.exists_punit_bounded_selection_not_s1` exhibits `PUnit` where `(2)` holds for every `f : ℕ → ℕ` while `(1)` fails; both are combined in `Papers.arxiv_2102_12901.exists_isPawlikowski_counterexamples_bounded_selection`.
     - Assuming `[Nontrivial P]` and `{n : ℕ | 0 < f n}.Infinite` (in particular `∀ n, 0 < f n`), both directions hold unconditionally (even without `Order.IsSupMeetDistrib P`), proved in `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_bounded_selection`, `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_bounded_selection_of_pos`, and `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_of_isPawlikowski_iff_bounded_selection`.

## Module Structure & Section Mapping

All declarations in this formalization live strictly inside `namespace Papers.arxiv_2102_12901` (built atop shared order-theoretic and selection-game carriers in `PaperLib`).

- [Papers/arxiv_2102_12901.lean](Papers/arxiv_2102_12901/): Public umbrella module re-exporting all sections below.
- [Defs.lean](Papers/arxiv_2102_12901/Defs.lean) (Core Definitions & API):
  - `Papers.arxiv_2102_12901.IsTailSet`, `Papers.arxiv_2102_12901.IsNiceLatticeTree`, `Papers.arxiv_2102_12901.IsStrictNiceLatticeTree`, `Papers.arxiv_2102_12901.niceTreeLevel`.
  - `Papers.arxiv_2102_12901.IsPrePawlikowski`, `Papers.arxiv_2102_12901.IsPawlikowski`, `Papers.arxiv_2102_12901.IsHurewiczLattice`, together with `_def`, `_iff`, and projection lemmas.
- [TailSets.lean](Papers/arxiv_2102_12901/TailSets.lean) (Section 1 — Tail-Set Lemma):
  - Repaired Tail-Set Lemma (`Papers.arxiv_2102_12901.isTailSet_niceTreeLevel`) for strictly monotone nice lattice trees, unconditional `Set ℕ` witness (`Papers.arxiv_2102_12901.exists_isStrictNiceLatticeTree_set_nat`), and `Fin 3` sharpness counterexample (`Papers.arxiv_2102_12901.exists_isNiceLatticeTree_not_isTailSet_niceTreeLevel`).
- [Basic.lean](Papers/arxiv_2102_12901/Basic.lean) (Section 1 — Order-Theoretic Hurewicz Theorem):
  - Pointless Hurewicz Theorem (`Papers.arxiv_2102_12901.hasFinSelection_supCovers_iff_not_hasWinningFinStrategyOne`, ``): in any lattice with enough meet-primes, $S_{\mathrm{fin}}(\mathsf{V}_p, \mathsf{V}_p)$ holds iff Player I has no winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_p, \mathsf{V}_p)$.
- [Rothberger.lean](Papers/arxiv_2102_12901/Rothberger.lean) (Section 2 — Pointless Pawlikowski Theorem):
  - Countable product preservation (`Papers.arxiv_2102_12901.hasFinSelection_supCovers_top_pi`, `Papers.arxiv_2102_12901.isPrePawlikowski_and_hasFinSelection_supCovers_top_pi`, `Papers.arxiv_2102_12901.pi_isPrePawlikowski_and_hasFinSelection`).
  - Strong-defeat proposition (`Papers.arxiv_2102_12901.exists_legalFinPlay_forall_not_le_infinitely_often`, `Papers.arxiv_2102_12901.exists_legalFinPlay_forall_not_le_infinitely_often_of_isPrePawlikowski`, ``).
  - Repaired single-selection extraction lemma (`Papers.arxiv_2102_12901.exists_mem_range_supCovers_top_of_frequently_not_le`, `Papers.arxiv_2102_12901.exists_mem_range_supCovers_of_isPrePawlikowski`), `Bool` counterexample without nonemptiness (`Papers.arxiv_2102_12901.exists_frequently_not_le_not_exists_mem`), and unguarded subsequence variant (`Papers.arxiv_2102_12901.exists_strictMono_mem_supCovers_top_of_frequently_not_le`).
  - Pointless Pawlikowski Theorem (`Papers.arxiv_2102_12901.not_hasWinningSingleStrategyOne_supCovers_top`, `Papers.arxiv_2102_12901.not_hasWinningSingleStrategyOne_of_isPawlikowski`, `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_not_hasWinningSingleStrategyOne`, ``) and `Bool` witness (`Papers.arxiv_2102_12901.not_hasWinningSingleStrategyOne_supCovers_top_bool`).
- [Topological.lean](Papers/arxiv_2102_12901/Topological.lean) (Introduction & Sections 1–2 — Topological Corollaries):
  - Open-set lattice bridges and Topological Hurewicz Corollaries (`Papers.arxiv_2102_12901.hasFinSelection_unrestrictedOpenCovers_iff_not_hasWinningFinStrategyOne`, `Papers.arxiv_2102_12901.hasFinSelection_properOpenCovers_iff_not_hasWinningFinStrategyOne`).
  - Open-set lattice bridges and Topological Pawlikowski Corollaries (`Papers.arxiv_2102_12901.hasSingleSelection_unrestrictedOpenCovers_iff_not_hasWinningSingleStrategyOne`, `Papers.arxiv_2102_12901.hasSingleSelection_properOpenCovers_iff_not_hasWinningSingleStrategyOne`) and discrete `Bool` witnesses.
- [Comments.lean](Papers/arxiv_2102_12901/Comments.lean) (Section 3 — Further Comments):
  - Johnstone's spatiality characterization (`Papers.arxiv_2102_12901.isSpatial_frame_iff_hasEnoughInfPrimes`, `Papers.arxiv_2102_12901.isSpatial_lattice_iff_complete_hasEnoughInfPrimes`, `Papers.arxiv_2102_12901.isSpatial_frame_iff_frameIso_opens`, `Papers.arxiv_2102_12901.isSpatial_lattice_iff_frameIso_opens`).
  - Non-complete, non-spatial Pawlikowski lattice `Set.FiniteOrCofinite X` (`Papers.arxiv_2102_12901.finiteOrCofinite_isPawlikowski_and_not_complete`, `Papers.arxiv_2102_12901.finiteOrCofinite_prime_and_lub_char`, `Papers.arxiv_2102_12901.not_isSpatial_finiteOrCofinite_of_infinite`) together with game witnesses on `Set.FiniteOrCofinite ℕ` and counter-witnesses on `Set.FiniteOrCofinite ℝ`.
  - Bounded selection equivalence (`Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_bounded_selection`, `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_bounded_selection_of_pos`, `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_of_isPawlikowski_iff_bounded_selection`).
  - Hurewicz lattice property (`Papers.arxiv_2102_12901.IsHurewiczLattice.hasFinSelection`, `Papers.arxiv_2102_12901.isHurewiczLattice_bool`, `Papers.arxiv_2102_12901.not_isHurewiczLattice_finiteOrCofinite_real`, `Papers.arxiv_2102_12901.IsHurewiczLattice.opens_pointwise_cofinite`, `Papers.arxiv_2102_12901.isHurewiczLattice_opens_iff_pointwise_cofinite`, `Papers.arxiv_2102_12901.isHurewiczLattice_opens_iff_hasUnionFinSelection_properOpenCovers`).
- [Errata.lean](Papers/arxiv_2102_12901/Errata.lean): Compiling counterexamples on genuine carriers witnessing the repaired hypotheses in Sections 1–3.

### Supporting Reusable Modules

- `PaperLib.Topology.SelectionGames.Basic`: general two-player Scheepers selection games $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$ and $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$, bridges to `HasFinSelection` / `HasSingleSelection`, countable subcover strategy reductions, and proper-versus-unrestricted open-cover equivalences.
- `PaperLib.Order.PrimeLattice.Basic` and `PaperLib.Order.PrimeLattice.FiniteCofinite`: `Order.supCovers`, `Order.HasEnoughInfPrimes` (bridged to `Order.IsSpatial` on complete lattices and preserved by arbitrary products), `Order.IsSupMeetDistrib`, and `Set.FiniteOrCofinite`.

## Verification

Verified with scoped Lean compilation, linter checks, module-system checks, and axiom audits on `Papers.arxiv_2102_12901` (zero `sorry`s, zero warnings, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only).
