# Adaptable and Conflict Colouring Multigraphs With No Cycles of Length Three or Four (`arXiv:2107.04253v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jurgen Aliaj and Michael Molloy, *"Adaptable and conflict colouring multigraphs with no cycles of length three or four"* (`arXiv:2107.04253v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Adaptable and conflict colouring multigraphs with no cycles of length three or four*
- **Author(s)**: Jurgen Aliaj, Michael Molloy
- **Copyright**: Copyright © 2023 Jurgen Aliaj, Michael Molloy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04253 (`arXiv:2107.04253v1`); DOI: https://doi.org/10.1002/jgt.22956; Journal of Graph Theory (Rank #106)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, intermediate lemma, probabilistic tool, counterexample, and main theorem compiled in `main.tex` (`arXiv:2107.04253v1`, with the minor statement repairs to `Fact 1.4` documented under `## Formalization Notes` below) is formalized and proved under standard Lean axioms:

- **Main upper bounds (`Papers/arxiv_2107_04253/MainTheorems.lean`)**:
  - **Theorem 1.5 (`conflict_theorem`, `conflict_theorem_of_deltaThreshold`, `conflict_theorem_of_maxDegree_eq`)**: For every $\varepsilon > 0$, sufficiently large $\Delta > \Delta_0(\varepsilon)$, every finite loopless multigraph $G$ with no cycles of length $3$ or $4$ and $\Delta(G) \le \Delta$, every orientation and edge labeling with conflict degree $D(\tau) \le \Delta^{\frac{1}{4}\varepsilon^2/(\varepsilon + 5)^2}$, and vertex lists $|L(v)| \ge (2\sqrt{2} + \varepsilon)\sqrt{\Delta/\ln\Delta}$, there is a proper conflict $L$-list coloring.
  - **Corollary 1.6 (`clean_theorem`, `clean_theorem_of_maxDegree_eq`)**: Specialization at $\varepsilon = 45$, giving list size $\ge 50\sqrt{\Delta/\ln\Delta}$ and conflict degree $D(\tau) \le \Delta^{1/5}$.
  - **Theorem 1.1 (`adaptable_theorem`, `adaptable_theorem_of_maxDegree_le`)**: For every $\varepsilon > 0$ and sufficiently large finite loopless multigraph $G$ with no cycles of length $3$ or $4$, $G$ is $\lfloor(2\sqrt{2}+\varepsilon)\sqrt{\Delta/\ln\Delta}\rfloor$-adaptable list colorable and satisfies $\chi_a(G) \le \mathrm{ch}_a(G) \le (2\sqrt{2}+\varepsilon)\sqrt{\Delta/\ln\Delta}$.
  - **Joint intended-domain witnesses (`conflict_theorem_nonvacuity_witness`, `clean_theorem_nonvacuity_witness`, `adaptable_theorem_nonvacuity_witness`)**: Constructive finite regular girth-$\ge 5$ parallel-edge blowup multigraphs with $2 \le D(\tau) \le \Delta(G)^{p}$ satisfying all theorem hypotheses jointly.
- **Counterexamples & lower bounds (`Papers/arxiv_2107_04253/Counterexamples.lean`)**:
  - **Example 1.2 (`counterexample1Graph`, `counterexample1_conflictChoosability_gt_sqrt`)**: Explicit banana-plus-star multigraphs with no $3$- or $4$-cycles and $\mathrm{ch}_{\nleftrightarrow}(G) > \sqrt{\Delta}$.
  - **Fact 1.4 & Example 1.7 (`badfactF`, `blowupGraph`, `exists_uncolorable_multigraph_badfact`, `exists_uncolorable_multigraph_two_sqrt_two`, `exists_uncolorable_multigraph_two_sqrt_two_add_eps`)**: Iterated parallel-edge blowups of regular girth-$\ge 5$ simple graphs using our formalization of Proposition 6 of Dvořák, Esperet, Kang, and Ozeki, together with Lean disproofs and repaired statements for the exact-equality and continuity slips recorded under `## Formalization Notes`.

## Formalization Notes

### 1. Fact 1.4 (``, `main.tex:109–111`, `arXiv:2107.04253v1`) and Example 1.7 (``, `main.tex:174–178`)

In `main.tex:109–111` (`arXiv:2107.04253v1`), Fact 1.4 states:

> For any constant $\alpha \geq 1$, there is a multigraph $G$ with maximum degree $\Delta$, no cycles of length 3 or 4, an assignment of lists each with size $\ell=\alpha\sqrt{\Delta/\ln\Delta}$, an edge labelling $\tau$ with $D(\tau) = \ell^{f(\alpha)}$, and such that $G$ does not have a proper conflict colouring, where $f(\alpha)$ is non-negative for $\alpha \geq 1$, non-decreasing, and tending to 1 as $\alpha$ approaches infinity. In particular, when $\alpha = 2\sqrt{2} + o(1)$ we have $f(\alpha) = \frac{15}{16}$.

In `main.tex:176–178`, Example 1.7 defines $f(\alpha) = 1 - 2^{-\lfloor \log_{\sqrt{2}} \alpha \rfloor - 1}$ by iterating an edge-blowup construction $\lfloor \log_{\sqrt{2}} \alpha \rfloor + 1$ times to obtain lists of size *at least* $\alpha \sqrt{\Delta / \ln \Delta}$. We record two minor statement discrepancies in `Fact 1.4` along with Lean disproofs and sharp repairs under standard Lean axioms in `Papers/arxiv_2107_04253/Counterexamples.lean`:

1. **Integer list size $\ell \ge \alpha\sqrt{\Delta / \ln\Delta}$ vs. exact equality $\ell = \alpha\sqrt{\Delta / \ln\Delta}$**:
   Because both the list size $\ell \in \mathbb{N}$ and the maximum degree $\Delta \in \mathbb{N}$ of a finite multigraph are natural numbers while $[1, \infty)$ is uncountable, exact real equality $\ell = \alpha\sqrt{\Delta / \ln\Delta}$ cannot hold for every constant $\alpha \ge 1$ (since $\alpha = \ell / \sqrt{\Delta / \ln\Delta}$ takes only countably many values for $\Delta \ge 2$). This matches the wording in the proof (`Example 1.7`, `main.tex:176`), which constructs lists of size *at least* $\alpha\sqrt{\Delta / \ln\Delta}$, while keeping the conflict-degree relation $D(\tau) = \ell^{f(\alpha)}$ exact.
   - **Lean disproofs**: `Papers.arxiv_2107_04253.literal_badfact_disproof_exact_list_size` and `Papers.arxiv_2107_04253.literal_badfact_disproof_graph_exact_list_size`.

2. **Right-sided $\alpha \in [2\sqrt{2}, 4)$ vs. two-sided $\alpha = 2\sqrt{2} + o(1)$ for $f(\alpha) = \frac{15}{16}$**:
   Since $\log_{\sqrt{2}}(2\sqrt{2}) = 3$, the step function $f(\alpha) = 1 - 2^{-\lfloor \log_{\sqrt{2}} \alpha \rfloor - 1}$ has a jump discontinuity at $\alpha = 2\sqrt{2}$: for $\alpha \in [2\sqrt{2}, 4)$ (approaching $2\sqrt{2}$ from above, as in $\alpha = 2\sqrt{2} + \varepsilon$ with $\varepsilon \ge 0$ in `Theorem 1.5`), $\lfloor \log_{\sqrt{2}} \alpha \rfloor = 3$ and $f(\alpha) = 1 - 2^{-4} = \frac{15}{16}$, whereas for $\alpha \in [2, 2\sqrt{2})$ (approaching $2\sqrt{2}$ from below), $\lfloor \log_{\sqrt{2}} \alpha \rfloor = 2$ and $f(\alpha) = 1 - 2^{-3} = \frac{7}{8} \ne \frac{15}{16}$.
   - **Lean disproofs**: `Papers.arxiv_2107_04253.badfactF_eq_seven_eighths` and `Papers.arxiv_2107_04253.not_eventually_badfactF_eq_fifteen_sixteenths_nhds`.

3. **Repaired statements**:
   - On $[2\sqrt{2}, 4)$, $f(\alpha) = \frac{15}{16}$ holds identically (`Papers.arxiv_2107_04253.badfactF_eq_fifteen_sixteenths`), alongside nonnegativity on $[1, \infty)$ (`Papers.arxiv_2107_04253.badfactF_nonneg`), monotonicity on $[1, \infty)$ (`Papers.arxiv_2107_04253.badfactF_monotoneOn`), and $\lim_{\alpha \to \infty} f(\alpha) = 1$ (`Papers.arxiv_2107_04253.tendsto_badfactF_atTop`).
   - For every real $\alpha \ge 1$ and every degree lower bound $\Delta_{\min} \in \mathbb{N}$, iterating the edge-blowup construction on regular girth-$\ge 5$ graphs yields a finite nonempty loopless multigraph $G$ with no cycles of length $3$ or $4$, maximum degree $\Delta \ge \max(\Delta_{\min}, 2)$, integer list size $\ell \ge \alpha\sqrt{\Delta / \ln\Delta}$, and an orientation and edge labelling $\tau$ with exact conflict degree $D(\tau) = \ell^{f(\alpha)}$ (in particular $D(\tau) = \ell^{15/16}$ at $\alpha = 2\sqrt{2}$ and for all $\alpha = 2\sqrt{2} + \varepsilon \in [2\sqrt{2}, 4)$) admitting no proper conflict colouring from lists of size $\ell$ (`Papers.arxiv_2107_04253.exists_uncolorable_multigraph_badfact`, `Papers.arxiv_2107_04253.exists_uncolorable_multigraph_two_sqrt_two`, and `Papers.arxiv_2107_04253.exists_uncolorable_multigraph_two_sqrt_two_add_eps`).

### 2. Standing Conventions

- Multigraphs are modeled as finite loopless graphs `[G.Loopless] [Finite V(G)] [Finite E(G)]` matching the paper's finite probabilistic-method setting without self-loops.
- Reed's local lemma (`Lemma 3.1`, `main.tex:325–327`, recalled as `Papers.arxiv_2107_04253.reed_local_lemma`) carries the positive list-size assumption $0 < \ell$ (with sharpness witnesses for $\ell = 0$ and loops in `PaperLib.Combinatorics.Graph.ConflictColoring`: `Graph.Orientation.exists_not_isConflictListColoring_zero_list_counterexample` and `Graph.Orientation.exists_not_isConflictListColoring_bouquet_counterexample`).
- `Lemma 3.6` (``, `main.tex:500–502`, formalized as `Papers.arxiv_2107_04253.ratio_strict_decreasing`) carries $1 \le i$ matching the natural-number predecessor index $i - 1$.

## Module Map

### Paper Modules (`Papers/arxiv_2107_04253/`)

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2107_04253.lean`](Papers/arxiv_2107_04253/) | Root export module importing all paper components |
| [`Parameters.lean`](Papers/arxiv_2107_04253/Parameters.lean) | `beta`, `constK`, `thresh`, `dBound`, guarded `(LSeq, TSeq)` and `(LPrimeSeq, TPrimeSeq)`, Taylor bounds, and `deltaThreshold` |
| [`Defs.lean`](Papers/arxiv_2107_04253/Defs.lean) | `PartialListColoring`, `pairConflictDegree`, `conflictDegree`, `NSet`, `tParam`, `tTotal`, `IsPartialConflictColoring`, `SatisfiesPropertyP`, `NoDuplicateConstraints`, and initial color truncation (`Claim 3.4`, `Modification 1`) |
| [`Analysis.lean`](Papers/arxiv_2107_04253/Analysis.lean) | Concentration tail bounds, strict decrease of $T_i / L_i$ (`Lemma 3.6`), bounds on $\mathrm{Keep}_i$ (`Lemma 3.7`), proximity (`Lemma 3.12`), and stopping step `iAst` (`Lemma 3.13`) |
| [`Counterexamples.lean`](Papers/arxiv_2107_04253/Counterexamples.lean) | `Example 1.2`, `badfactF` statement analysis, and `Example 1.7` iterated blowups (`Fact 1.4`) |
| [`StepKernel.lean`](Papers/arxiv_2107_04253/StepKernel.lean) | Step-1 truncation (`truncLists`, `slotColor`), `Claim 3.2` keep-probability bounds, and independent product space (`stepMeasure`) |
| [`Expectation.lean`](Papers/arxiv_2107_04253/Expectation.lean) | Wasteful Colouring Procedure transition (`nextState`), deterministic invariant preservation, two-hop locality, and `Lemma 3.9` expectation bounds |
| [`ListConcentration.lean`](Papers/arxiv_2107_04253/ListConcentration.lean) | `Lemma 3.10(a)` list-size concentration via Molloy–Reed Talagrand |
| [`ConflictDecomp.lean`](Papers/arxiv_2107_04253/ConflictDecomp.lean) | Triangle- and $C_4$-free decomposition of $t'_{i+1}(v, c)$ into $X_1, X_2, Y_1, Y_2$ and Talagrand bounds |
| [`ConflictConcentration.lean`](Papers/arxiv_2107_04253/ConflictConcentration.lean) | `Lemma 3.10(b)` conflict-count concentration combining Talagrand and multiplicative Chernoff bounds |
| [`Procedure.lean`](Papers/arxiv_2107_04253/Procedure.lean) | `Lemma 3.11` single-step and multi-step Lovász Local Lemma propagation of Property `P(i)` |
| [`MainTheorems.lean`](Papers/arxiv_2107_04253/MainTheorems.lean) | `reed_local_lemma` (`Lemma 3.1`), deduplication + Reed completion, `Theorem 1.5`, `Corollary 1.6`, `Theorem 1.1`, and joint intended-domain witnesses |

### Reusable Library Foundations (`PaperLib/`)

| Module | Contents |
| :--- | :--- |
| [`PaperLib/Combinatorics/Graph/ConflictColoring.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Graph/ConflictColoring.lean) | Short-cycle exclusion, `maxDegree`, adaptable/conflict coloring & choosability, greedy & deduplication bridges, Reed's conflict local lemma, regular girth-$\ge 5$ graph existence, and DEKO Proposition 6 |
| [`PaperLib/Probability/Concentration/MolloyReedTalagrand.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Concentration/MolloyReedTalagrand.lean) | Expectation-centered two-sided Molloy–Reed Talagrand inequality on heterogeneous finite product probability spaces and discrete specialization |

Also imports existing `PaperLib.Probability.Combinatorics.LovaszLocalLemma`, `PaperLib.Probability.Concentration.MultiplicativeChernoff`, and `TauCeti.Probability.Independence.DisjointBlocks`.
