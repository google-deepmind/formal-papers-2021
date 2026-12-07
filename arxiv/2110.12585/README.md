# Towards Partial Monitoring: It is Always too Soon to Give Up (`arXiv:2110.12585v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Towards Partial Monitoring: It is Always too Soon to Give Up* by
Angelo Ferrando and Rafael C. Cardoso.

## Formalization Notes

All citations below refer to the compiled LaTeX source
`fmas-monitorability.tex` (and its included figure files under
`fig/`) of `arXiv:2110.12585v1` (FMAS 2021 / EPTCS 348).

### 1. Example 3 (`ex:universallyPZ`) and Figure 4 (`fig:universallyPZ`): Implication vs. Conjunction and Time Alignment

- **Source location**: `fmas-monitorability.tex`, Example 3 (line 195)
  and `fig/example-universallyPZ.tex` (Figure 4),
  `arXiv:2110.12585v1`.
- **Note**: The example writes the LTL specification as
  \[
    \varphi = (ev_1 \to \lozenge ev_2) \lor (ev_3 \to \square ev_4)
  \]
  over the event alphabet $\Sigma = \{ev_1, ev_2, ev_3, ev_4\}$, and Figure 4 displays a 5-state
  Moore machine whose initial state outputs $?$, transitions to $\bot$ upon reading $ev_2$ or
  $ev_4$, transitions to the left branch upon $ev_1$ (accepting with $\top$ upon $ev_2$), and
  transitions to the right branch upon $ev_3$ (looping with $?$ on $ev_4$ and transitioning to
  $\bot$ on any event in $* \setminus ev_4$).

  Over single-event traces $u \in \Sigma^\omega$ (where at most one event occurs at time $0$, i.e.,
  $u(0) = ev_1$ and $u(0) = ev_3$ are mutually exclusive), the disjunction of implications
  $(ev_1 \to \lozenge ev_2) \lor (ev_3 \to \square ev_4)$ holds identically on every infinite
  trace: if $u(0) = ev_1$, then $u(0) \neq ev_3$ makes $ev_3 \to \square ev_4$ vacuously true;
  if $u(0) \neq ev_1$, then $ev_1 \to \lozenge ev_2$ is vacuously true. Hence every finite prefix
  (including the empty trace $\epsilon$ and $[ev_2]$) is a good prefix with standard monitor
  verdict $\top$, disagreeing with Figure 4.
- **Lean counterexample**: `Papers.arxiv_2110_12585.ex3FormulaLiteral_tautology` and
  `Papers.arxiv_2110_12585.ex3FormulaLiteral_counterexample_to_figure4` in
  `Papers/arxiv_2110_12585/Examples.lean` prove that `ex3FormulaLiteral` evaluates to `.tt` on all
  finite traces, whereas `ex3FigureMoore` outputs `.unknown` on `[]` and `.ff` on `[ev₂]`.
- **Formalized statement**: Replacing the implications $\to$ by conjunctions $\land$ (matching the
  branching structure of Example 2 and Figure 4) and shifting the right branch's safety obligation
  by one step after observing $ev_3$ yields
  \[
    \varphi_{\mathrm{rep}} = (ev_1 \land \lozenge ev_2) \lor (ev_3 \land \bigcirc \square ev_4).
  \]
  Theorem `Papers.arxiv_2110_12585.ex3FigureMoore_output_eval` in `Papers/arxiv_2110_12585/Examples.lean` proves that
  `ex3FigureMoore` (Figure 4) implements `Formula.standardEventMonitor ex3FormulaRepaired` on every finite
  trace $\sigma \in \Sigma^*$, and `Papers.arxiv_2110_12585.ex3FormulaRepaired_universallyPZ` proves that
  $\varphi_{\mathrm{rep}} \in \forall_{\mathrm{PZ}}$.

### 2. Example 6 (`ex:casestudy2`) and Figure 8 (`fig:case-study-fsm1` / `fig:case-study-fsm2`): Omitted Transition Label on Left Branch

- **Source location**: `fmas-monitorability.tex`, Example 6 (lines
  309–333), `fig/case-study-fsm1.tex` (lines 82–88, Figure 8a), and `fig/case-study-fsm2.tex`
  (lines 82–88, Figure 8b), `arXiv:2110.12585v1`.
- **Note**: For
  \[
    \varphi_6 = \text{rad\_low} \mathbin{\mathrm{U}}
      \bigl((\text{rad\_high} \land \lozenge \text{mv\_dec}) \lor
        (\text{rad\_medium} \land \square\lozenge (\text{insp\_t1} \lor \dots \lor \text{insp\_tn}))\bigr),
  \]
  the self-loop label on the left inconclusive state (`highWait`, reached after observing
  `rad_high`) lists `rad_low, rad_high, insp_t1, ..., insp_tn`, omitting `rad_medium`. In a total
  deterministic Moore machine $\delta : Q \times \Sigma \to Q$ over the rover alphabet (`n ≥ 1`),
  observing `rad_medium` after `rad_high` still leaves $\lozenge \text{mv\_dec}$ unresolved, so any
  routing of `(highWait, rad_medium)` to a state other than `highWait` produces an incorrect
  verdict.
- **Lean counterexample**: `Papers.arxiv_2110_12585.ex6MooreVariant_counterexample_of_ne_highWait` in
  `Papers/arxiv_2110_12585/CaseStudy.lean` proves that for every `n > 0` and every state
  `qMed ≠ .highWait` in the 5-state automaton `Ex6State`, setting
  `step .highWait .radMedium = qMed` (`ex6MooreVariant n qMed`) causes both the 3-valued Moore
  machine and its reachability-derived 4-valued partial monitor to disagree with
  `Formula.standardEventMonitor (ex6Formula n)` and `Formula.partialEventMonitor (ex6Formula n)` (on
  `[.radHigh, .radMedium]` or `[.radHigh, .radMedium, .moveToDecontamination]`).
- **Formalized statement**: Completing the self-loop on `highWait` to all events other than
  `move_to_decontamination` (`* \setminus mv_dec`, i.e., `ex6Moore n := ex6MooreVariant n .highWait`),
  theorems `Papers.arxiv_2110_12585.ex6Moore_output_eval`, `Papers.arxiv_2110_12585.ex6PartialMoore_output_eval`, and
  `Papers.arxiv_2110_12585.ex6PartialMoore_outputs` in `Papers/arxiv_2110_12585/CaseStudy.lean` establish exact
  agreement on every finite trace $\sigma \in \Sigma^*$ for all $n > 0$.

## Source & Attribution

- **Title**: *Towards Partial Monitoring: It is Always too Soon to Give Up*
- **Authors**: Angelo Ferrando, Rafael C. Cardoso
- **Copyright**: Copyright © 2021 Angelo Ferrando and Rafael C. Cardoso (retained under the source
  paper's Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2110.12585](https://arxiv.org/abs/2110.12585)
  (`arXiv:2110.12585v1`), published in M. Farrell & M. Luckcuck (Eds.), *Proceedings of the Third
  Workshop on Formal Methods for Autonomous Systems (FMAS 2021)*, Electronic Proceedings in
  Theoretical Computer Science (EPTCS) 348, pp. 38–53, 2021, DOI:
  [10.4204/EPTCS.348.3](https://doi.org/10.4204/EPTCS.348.3)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source paper and this
  adapted formalization are provided as-is, without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (including all `.lean` modules
  under `Papers/arxiv_2110_12585/`, as well as `README.md` and
  `## Formalization Notes`) is an AI-generated adapted work translating and formalizing the mathematical
  definitions, proofs, and worked examples from `arXiv:2110.12585v1` into Lean 4. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: The formalization covers all definitions, automata-theoretic
  constructions, monitorability hierarchy theorems, partial-monitor soundness proofs, step-counted
  complexity bounds, and concrete finite-state examples in Sections 2–4.1 of `arXiv:2110.12585v1`.
  - Section 2 (`sec:preliminaries`): Propositional LTL syntax, derived operators (`→`, `R`, `□`,
    `◇`), infinite-trace semantics, standard three-valued monitors (`Mon_φ : Σ* → 𝔹₃`),
    nondeterministic Büchi automata (`NBA`), the Vardi–Wolper LTL-to-NBA construction
    (`LTL.Formula.toNBA` with `language_toNBA`), per-state nonemptiness (`NBA.nonemptyStates`),
    prefix NFAs (`NBA.prefixNFA`), determinized prefix DFAs (`NBA.prefixDFA`), and the
    Bauer–Leucker–Schallhart product Moore machine (`LTL.mooreMonitorOfNBAs`,
    `Papers.arxiv_2110_12585.Formula.mooreEventMonitor`, Figure 1).
  - Section 3 (`sec:monitorability`): Pnueli–Zaks `σ`-monitorability, `∃_PZ`, `∀_PZ`, `Safe`,
    `CoSafe`, and `NonMonitorable` (Definitions 2–6), the full inclusion hierarchy
    `Safe, CoSafe ⊆ ∀_PZ ⊆ ∃_PZ` and `NonMonitorable = (∃_PZ)ᶜ` (`Papers.arxiv_2110_12585.monitorability_hierarchy`),
    and strict separation witnesses across all regions of Figure 5
    (`Papers.arxiv_2110_12585.exists_strict_hierarchy_witnesses`).
  - Section 4 (`sec:partial-monitoring`): Four-valued partial monitors (`Mon_φ : Σ* → 𝔹₄`,
    Definition 7), the formalism-agnostic Moore-machine reachability transformation
    (`LTL.toPartialMooreMonitor`) and its computable finite-state version
    (`LTL.toPartialMooreMonitorComputable`), proved exact against `LTL.partialMonitor` on arbitrary
    Moore machines (`LTL.toPartialMooreMonitor_output_eval_eq_partialMonitor`), step-counted
    backward-reachability execution in `N² + N E` inspections bounded doubly exponentially in
    `φ.size` (`Papers.arxiv_2110_12585.Formula.mooreEventMonitor_backwardReach_steps_le`), and Examples 1–4
    (`Examples.lean`).
  - Section 4.1 (`sec:example`): The nuclear-facility inspection rover case study parameterized over
    arbitrary `n > 0` tanks (`CaseStudy.lean`), covering Examples 5 and 6 and Figures 7–8.
- **Out of scope**: Sections 4.2–6 describe Java/LamaConv software tooling and qualitative
  engineering discussion without formal theorems and are not formalized.
- **Formalization notes**: See `## Formalization Notes` for two verified discrepancies in Example 3 / Figure 4
  and Example 6 / Figure 8.

## Section-to-Module Mapping

| Paper Section / Result | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (LTL, `Mon_φ`, Fig. 1) | `Papers/arxiv_2110_12585/Monitorability.lean` | `Formula.standardEventMonitor`, `Formula.mooreEventMonitor`, `Formula.mooreEventMonitor_output_eval` |
| Sec. 3 (Monitorability, Fig. 5) | `Papers/arxiv_2110_12585/Monitorability.lean` | `monitorability_hierarchy`, `exists_strict_hierarchy_witnesses` |
| Sec. 4 (Partial monitors, Def. 7, complexity) | `Papers/arxiv_2110_12585/Monitorability.lean` | `Formula.partialEventMonitor`, `Formula.partialMooreEventMonitor`, `Formula.partialMooreEventMonitor_computable_eq`, `Formula.mooreEventMonitor_backwardReach_steps_le` |
| Examples 1–4 & Figs. 2, 3, 4, 6 | `Papers/arxiv_2110_12585/Examples.lean` | `ex1Moore_output_eval`, `ex2Moore_output_eval`, `ex4PartialMoore_output_eval`, `ex3FigureMoore_output_eval`, `ex3FormulaLiteral_counterexample_to_figure4` |
| Sec. 4.1 (Examples 5–6, Figs. 7–8) | `Papers/arxiv_2110_12585/CaseStudy.lean` | `RoverEvent`, `ex5Formula_isNonMonitorable`, `ex5Moore_partial_eq_giveUp`, `ex6Moore_output_eval`, `ex6PartialMoore_output_eval`, `ex6MooreVariant_counterexample_of_ne_highWait` |
