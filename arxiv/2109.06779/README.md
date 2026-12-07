# Autonomous Domination (`arXiv:2109.06779v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Ulrickson, *"Autonomous Domination"* (`arXiv:2109.06779v1`,
`autonomousDomination.tex`).

## Source & Attribution

- **Title**: *Autonomous Domination*
- **Author(s)**: Peter Ulrickson
- **Copyright**: Copyright © 2021 Peter Ulrickson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06779 (`arXiv:2109.06779v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Coverage**: All definitions, bounds, computational lemmas, graph families ($P_n$, $C_n$, $K_p \square K_q$, $P_2 \square P_n$, $K_{2,b}$), edge-addition and excess-guard counterexamples, and the Section 7 parameter-realizability theorem (`thm:Realizability`) from `autonomousDomination.tex` (`arXiv:2109.06779v1`) are formalized on canonical `SimpleGraph` carriers (`Mathlib`, `PaperLib.Combinatorics.Domination.*`, and `PaperLib.Combinatorics.SimpleGraph.Eternal`), together with compiling counterexamples and repaired formulations for the source discrepancies documented under `## Formalization Notes` below.
- **Notation**: In Lean 4, natural numbers begin at `0` (`0 : ℕ`), whereas several graph constructions in the source preprint implicitly treat "natural number" as a positive integer (`≥ 1`). Statements where this distinction matters are explicitly guarded (`1 ≤ a`, `1 ≤ m`, `1 ≤ n`, etc.) and the exact `0`-indexed characterization `realizability_iff` is proved alongside `realizability_positive`.
- **Secure domination naming**: Cockayne–Grobler–Gründlingh–Mynhardt–van Vuuren's single-guard-move secure domination is formalized in `PaperLib.Combinatorics.SimpleGraph.Eternal` as `SimpleGraph.IsGuardSecureDominatingSet` and `SimpleGraph.guardSecureDominationNumber` to distinguish it from Brigham–Dutton–Hedetniemi's secure-set domination (`SimpleGraph.IsSecureDominatingSet`, `SimpleGraph.secureDominationNumber` in `PaperLib.Combinatorics.SimpleGraph.SecureDomination`).

## Module Map

### Paper Modules (`Papers.arxiv_2109_06779`)

- [`Papers/arxiv_2109_06779.lean`](Papers/arxiv_2109_06779/): Umbrella module re-exporting the paper formalization.
- [`AutonomousDomination.lean`](Papers/arxiv_2109_06779/AutonomousDomination.lean): Core definitions (`IsAutonomousDominatingFamily`, `IsAutonomousDominatingSet`, `autonomousDominationNumber`), orbit characterization, elementary bounds ($\gamma \le \gamma_s \le \gamma_\infty \le \gamma_{\mathrm{aut}} \le \gamma_{\mathrm{fp}} \le |V| - \delta$), complete/edgeless benchmarks, and the unit eternal domination characterization (`autonomousDominationNumber_eq_one_of_eternal_eq_one`).
- [`ComputationalMethods.lean`](Papers/arxiv_2109_06779/ComputationalMethods.lean): Independent-set inclusion (`exists_superset_of_isIndepSet`), induced-complement reconfiguration (`reflTransGen_adjacentDominatingSets_of_superset_isDominatingSet`), the uniform secure-domination bound (`autonomousDominationNumber_le_of_forall_isSecureDominatingSet`), the clique-partition formula (`autonomousDominationNumber_eq_of_clique_partition`), and disjoint-union / connected-component additivity (`autonomousDominationNumber_sum`, `autonomousDominationNumber_sigmaGraph`).
- [`BasicExamples.lean`](Papers/arxiv_2109_06779/BasicExamples.lean): The $P_4$ separation ($\gamma_{\mathrm{aut}}(P_4) = 2 < 3 = \gamma_{\mathrm{fp}}(P_4)$), $P_4$ vacuity witness for the missing $\gamma(G) \le k$ hypothesis, $K_3$-with-two-leaves converse witness, and the $6$-vertex master-planner / complement-$3$-colorable separation ($\gamma_\infty = 3 < 4 = \gamma_{\mathrm{aut}}$).
- [`PathsAndCycles.lean`](Papers/arxiv_2109_06779/PathsAndCycles.lean): Domination parameters of small paths ($P_2, P_3$), general paths ($P_n$ for $n \ge 4$, $\gamma_{\mathrm{aut}}(P_n) = n - 2$), small cycles ($C_3, C_4, C_5$), and general cycles ($C_n$ for $n \ge 6$, $\gamma_{\mathrm{aut}}(C_n) = n - 3$).
- [`GraphFamilies.lean`](Papers/arxiv_2109_06779/GraphFamilies.lean): Complete graph products $K_p \square K_q$ ($p \le q$), ladder graphs $P_2 \square P_n$ ($n \ge 3$, plus boundary witnesses $n = 1, 2$), and complete bipartite graphs $K_{2,b}$ ($b \ge 2$).
- [`Counterexamples.lean`](Papers/arxiv_2109_06779/Counterexamples.lean): Section 6 edge-addition non-monotonicity ($P_3 < K_3$, the two-prism `fig:House` pair, $C_5 \oplus K_3$ vs. bridged union) and the `9`-vertex excess-guard non-super-hereditarity counterexample (`houseWithConnectionGraph`).
- [`RealizabilityAB.lean`](Papers/arxiv_2109_06779/RealizabilityAB.lean): Families $\mathcal{A}_n$, literal $\mathcal{B}_{m,n}$, extended $\mathcal{B}^{\mathrm{ext}}_{m,n}$, repaired $m = 0$ family $\mathcal{B}^0_n$, and boundary/discrepancy witnesses for $\mathcal{A}_2$, $\mathcal{B}_{0,0}$, and $\mathcal{B}^{\mathrm{ext}}_{1,0}$.
- [`RealizabilityCD.lean`](Papers/arxiv_2109_06779/RealizabilityCD.lean): Families $\mathcal{C}_{m,n}$ and $\mathcal{D}_{m,n}$, plus boundary witnesses for $m = 0$ and $n = 0$.
- [`RealizabilityEF.lean`](Papers/arxiv_2109_06779/RealizabilityEF.lean): Families $\mathcal{E}_{m,n}$ and $\mathcal{F}_{\ell,m,n}$, plus boundary witnesses for $\ell = 1$, $m = 0$, and $n = 0$.
- [`Realizability.lean`](Papers/arxiv_2109_06779/Realizability.lean): Section 7 realizability theorem (`realizability_positive`), full `ℕ` characterization (`realizability_iff`), and source-discrepancy witnesses for `thm:Realizability`.

### Reusable Prerequisite Module

- [`PaperLib/Combinatorics/SimpleGraph/Eternal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/Eternal.lean): General theory of single-edge token sliding (`AdjacentSets`, `AdjacentDominatingSets`, connected pebble sliding), single-guard-move secure domination (`IsGuardSecureDominatingSet`, `guardSecureDominationNumber`), set-based eternal domination ($\gamma_\infty$, `IsSetEternalDominatingSet`, bridged to canonical `SimpleGraph.eternalDominationNumber` from `PaperLib.Combinatorics.Domination.EternalDomination`, independent-set lower bound, clique-cover and complement-coloring upper bounds, disjoint-union additivity), and foolproof eternal domination ($\gamma_{\mathrm{fp}} \le |V| - \delta$).

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source
`autonomousDomination.tex` of Peter Ulrickson,
*"Autonomous Domination"* (`arXiv:2109.06779v1`). Each discrepancy identified during
formalization has a compiling counterexample witness and a sharp repaired theorem proved under
standard Lean axioms.

1. **Uniform secure-domination bound requires $\gamma(G) \le k$ (`thm:secDomBound`, `autonomousDomination.tex:279–285`, `arXiv:2109.06779v1`)**
   - **Source statement**: If every dominating set of size $k$ is secure dominating, then $\gamma_{\mathrm{aut}}(G) \le k$.
   - **Note**: Without the existence hypothesis $\gamma(G) \le k$ (or the explicit assumption that at least one dominating set of size $k$ exists), the universal condition over dominating sets of size $k$ holds vacuously whenever $k < \gamma(G)$.
   - **Witness & repair**: `Papers.arxiv_2109_06779.exists_forall_isSecureDominatingSet_card_one_and_lt_autonomousDominationNumber` (`BasicExamples.lean`) proves that on the connected path $P_4$ with $k = 1$, every dominating set of cardinality `1` is vacuously secure dominating, yet $\gamma_{\mathrm{aut}}(P_4) = 2 > 1$. The repaired theorem `Papers.arxiv_2109_06779.autonomousDominationNumber_le_of_forall_isSecureDominatingSet` (`ComputationalMethods.lean`) includes the hypothesis `G.dominationNumber ≤ k`.

2. **Ladder graphs $P_2 \square P_n$ require $n \ge 3$ (`autonomousDomination.tex:391–399`, `arXiv:2109.06779v1`)**
   - **Source statement**: The ladder graph $P_2 \times P_n$ has $\gamma_{\mathrm{aut}}(P_2 \times P_n) = 2n - 3$.
   - **Note**: The formula $2n - 3$ requires $3 \le n$. At $n = 1$, $P_2 \square P_1 \cong K_2$ has $\gamma_{\mathrm{aut}} = 1$ (whereas $2n - 3 = -1$ in $\mathbb{Z}$); at $n = 2$, $P_2 \square P_2 \cong C_4$ has $\gamma_{\mathrm{aut}} = 2 \ne 1$.
   - **Witness & repair**: `Papers.arxiv_2109_06779.autonomousDominationNumber_ladderGraph_one` ($1$) and `Papers.arxiv_2109_06779.autonomousDominationNumber_ladderGraph_two` ($2$), together with the repaired theorem `Papers.arxiv_2109_06779.autonomousDominationNumber_ladderGraph` for `3 ≤ n` (`GraphFamilies.lean`).

3. **Autonomous domination number of $C_5 \amalg K_3$ (`autonomousDomination.tex:437`, `arXiv:2109.06779v1`)**
   - **Source statement**: The prose in Section 6.1 writes that $C_5 \amalg K_3$ has autonomous domination number $5$ before adding a bridge edge to obtain $\gamma_{\mathrm{aut}} = 6$.
   - **Note**: Because $\gamma_{\mathrm{aut}}(C_5) = 3$ and $\gamma_{\mathrm{aut}}(K_3) = 1$, disjoint-union additivity (`disjointUnion`) yields $\gamma_{\mathrm{aut}}(C_5 \oplus K_3) = 3 + 1 = 4 \ne 5$. Adding the bridge edge increases $\gamma_{\mathrm{aut}}$ from $4$ to $6$, so the edge-addition counterexample itself holds.
   - **Witness**: `Papers.arxiv_2109_06779.autonomousDominationNumber_cycleGraph_five_sum_top` ($4$) and `Papers.arxiv_2109_06779.autonomousDominationNumber_cycleGraph_five_sum_top_lt_bridged` ($4 < 6$) (`Counterexamples.lean`).

4. **Family $\mathcal{A}_n$: autonomous domination number is $n + 2$, not $n + 1$ (`autonomousDomination.tex:474–509`, `arXiv:2109.06779v1`)**
   - **Source statement**: For $n \ge 2$, $\gamma(\mathcal{A}_n) = 1$, $\gamma_\infty(\mathcal{A}_n) = 2$, and $\gamma_{\mathrm{aut}}(\mathcal{A}_n) = n + 1$.
   - **Note**: In the lower bound, the proof checks guard counts $2 \le g \le n$ and omits $g = n + 1$. At $g = n + 1$, the dominating set $\{c, a_{n+1}, \dots, a_{2n}\}$ moves via $(c, a_n)$ to the $(n+1)$-element dominating set $\{a_n, a_{n+1}, \dots, a_{2n}\}$, which is not secure dominating against an attack at $a_{2n+1}$ (moving $a_n$ to $a_{2n+1}$ leaves $b_1$ unguarded, and moving $a_j$ for $n+1 \le j \le 2n$ to $a_{2n+1}$ leaves $b_j$ unguarded). Consequently, $\gamma_{\mathrm{aut}}(\mathcal{A}_n) = n + 2$ for all $1 \le n$.
   - **Witness & repair**: `Papers.arxiv_2109_06779.autonomousDominationNumber_graphA` ($\gamma_{\mathrm{aut}}(\mathcal{A}_n) = n + 2$ for `1 ≤ n`) and `Papers.arxiv_2109_06779.autonomousDominationNumber_graphA_two_ne` ($\gamma_{\mathrm{aut}}(\mathcal{A}_2) = 4 \ne 3$) (`RealizabilityAB.lean`).

5. **Family $\mathcal{B}_{m,n}$: missing matching edges and spike accumulation for $m \ge 1$ (`autonomousDomination.tex:511–565`, `arXiv:2109.06779v1`)**
   - **Source statement**: $\gamma(\mathcal{B}_{m,n}) = \gamma_\infty(\mathcal{B}_{m,n}) = m + 2$ and $\gamma_{\mathrm{aut}}(\mathcal{B}_{m,n}) = m + n + 3$.
   - **Notes**:
     - Edge condition 3 specifies $(a_i, b_i)$ only for $1 \le i \le n$ (`graphB`), omitting $(a_i, b_i)$ for $n + 1 \le i \le 2n + 3$. Under this literal definition, every dominating set of $\mathcal{B}_{0,0}$ of size $2$ containing an $a$-vertex and a $b$-vertex is secure dominating, giving $\gamma_{\mathrm{aut}}(\mathcal{B}_{0,0}) = 2 \ne 3$.
     - Extending $(a_i, b_i)$ to all $1 \le i \le 2n + 3$ (`graphBExtended`) resolves Case 2 of the proof when $m = 0$, but when $m \ge 1$ guards can move into the two-vertex $c$-spikes $\{c^1_k, c^2_k\}$, reducing the remaining budget on the $a$- and $b$-cliques to fewer than $n + 3$ guards. At $(m, n) = (1, 0)$, $\gamma_{\mathrm{aut}}(\mathcal{B}^{\mathrm{ext}}_{1,0}) = 5 \ne 4$.
   - **Witnesses & repair**: `Papers.arxiv_2109_06779.autonomousDominationNumber_graphB_zero_zero_ne` ($2 \ne 3$), `Papers.arxiv_2109_06779.autonomousDominationNumber_graphBExtended_one_zero_ne` ($5 \ne 4$), and the repaired $m = 0$ extended family `graphBZero n` ($\mathcal{B}^0_n$) satisfying $\gamma = \gamma_\infty = 2$ and $\gamma_{\mathrm{aut}} = n + 3$ for all $n \ge 0$ (`Papers.arxiv_2109_06779.autonomousDominationNumber_graphBZero`, `RealizabilityAB.lean`). For $a \ge 3, b = a, c > a$, `Realizability.lean` uses $\mathcal{B}^0_{c-a-1} \oplus \bigsqcup_{i < a-2} K_2$ instead of $\mathcal{B}_{b-2, c-b-1}$.

6. **Boundary positivity bounds in families $\mathcal{C}_{m,n}$, $\mathcal{D}_{m,n}$, $\mathcal{E}_{m,n}$, and $\mathcal{F}_{\ell,m,n}$ (`autonomousDomination.tex:567–701`, `arXiv:2109.06779v1`)**
   - **Source statement**: The propositions for $\mathcal{C}_{m,n}$, $\mathcal{D}_{m,n}$, $\mathcal{E}_{m,n}$, and $\mathcal{F}_{\ell,m,n}$ do not explicitly state positivity constraints needed at parameter boundaries (and for $\mathcal{F}_{\ell,m,n}$, $\ell \ge 2$ is required even among positive integers; the text also writes $\mathcal{F}_{m,n}$ once at line 681 for $\mathcal{F}_{\ell,m,n}$ and assumes $k \ge n + 1$ in the intermediate set $\{a_1, c_1,\dots,c_n, b_1,\dots,b_{k-n-1}\}$ at line 595).
   - **Boundary witnesses**:
     - $\mathcal{C}_{2,0}$: `Papers.arxiv_2109_06779.eternalDominationNumber_graphC_two_zero` ($2 \ne 3$, `RealizabilityCD.lean`; requires $1 \le n$).
     - $\mathcal{D}_{0,2}$, $\mathcal{D}_{1,0}$: `Papers.arxiv_2109_06779.autonomousDominationNumber_graphD_zero_two` ($2 \ne 3$), `Papers.arxiv_2109_06779.dominationNumber_graphD_one_zero` ($1 \ne 2$), `Papers.arxiv_2109_06779.eternalDominationNumber_graphD_one_zero` ($2 \ne 3$, `RealizabilityCD.lean`; requires $1 \le m, 1 \le n$).
     - $\mathcal{E}_{0,1}$: `Papers.arxiv_2109_06779.eternalDominationNumber_graphE_zero_one` ($3 \ne 4$, `RealizabilityEF.lean`; requires $1 \le m$, and $1 \le n$ for $\gamma, \gamma_{\mathrm{aut}}$).
     - $\mathcal{F}_{1,1,2}$, $\mathcal{F}_{2,0,2}$, $\mathcal{F}_{2,1,0}$: `Papers.arxiv_2109_06779.autonomousDominationNumber_graphF_one_one_two` ($3 \ne 4$), `Papers.arxiv_2109_06779.autonomousDominationNumber_graphF_two_zero_two` ($3 \ne 4$), `Papers.arxiv_2109_06779.eternalDominationNumber_graphF_two_one_zero` ($3 \ne 4$, `RealizabilityEF.lean`; requires $2 \le \ell, 1 \le m, 1 \le n$).

7. **Parameter realizability theorem hypotheses and proof index formulas (`thm:Realizability`, `autonomousDomination.tex:714–752`, `arXiv:2109.06779v1`)**
   - **Source statement**: Let $a, b, c$ be natural numbers with $a \le b \le c$ and either $c = 1$ or $b > 1$; then a graph realizes $(\gamma, \gamma_\infty, \gamma_{\mathrm{aut}}) = (a, b, c)$. Inside the proof, nine case assignments give explicit witness graphs.
   - **Notes**:
     - Under $0 \in \mathbb{N}$, $(a, b, c) = (0, 1, 1)$ satisfies $0 \le 1 \le 1$ and $c = 1$, yet any finite graph with $\gamma(G) = 0$ is empty and therefore has $\gamma_\infty(G) = \gamma_{\mathrm{aut}}(G) = 0$. Positive realizability requires $1 \le a$ (or $a = 0 \to c = 0$ over all of $\mathbb{N}$).
     - Five proof case formulas are shifted/misprinted in `autonomousDomination.tex:724–750`: $\mathcal{A}_{c-2}$ for $\mathcal{A}_{c-1}$ ($a=1, b=2, c>2$); $\mathcal{C}_{b-1, c-b+1}$ for $\mathcal{C}_{b-1, b-1+c}$ ($a=1, b>2$); $\mathcal{B}^0_{c-3}$ for $\mathcal{B}_{0, c-1}$ ($a=2, b=2, c>2$); $K_a \square K_{a+1}$ ($c=a$) and $\mathcal{B}^0_{c-a-1} \oplus \bigsqcup_{i < a-2} K_2$ ($c>a$) for $\mathcal{B}_{b-2, c-b-1}$ ($a \ge 3, b = a$); and the heading $b = a \ge 2$ (misprint for $b \ge a + 2$) in the final $\mathcal{F}_{a, b-a-1, c-b+1}$ case.
   - **Witnesses & repair**: `Papers.arxiv_2109_06779.not_realizable_zero_one_one`, `Papers.arxiv_2109_06779.autonomousDominationNumber_graphC_two_five_ne` ($7 \ne 3$), `Papers.arxiv_2109_06779.autonomousDominationNumber_graphBZero_two_ne` ($5 \ne 3$), together with the repaired positive theorem `Papers.arxiv_2109_06779.realizability_positive` and full `ℕ` characterization `Papers.arxiv_2109_06779.realizability_iff` (`Realizability.lean`).
