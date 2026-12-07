# Deviation Estimates for Eulerian Edit Numbers of Random Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete formalization in Lean 4 (with standard axioms `propext`,
`Classical.choice`, and `Quot.sound` only) of `arXiv:2103.00770v1`:

> Ghurumuruhan Ganesan, *"Deviation estimates for Eulerian edit numbers of random graphs"*,
> `arXiv:2103.00770v1` [math.PR] (2021).

## Formalization Notes

All numbered results in `arXiv:2103.00770v1` (Theorem 1 ``, Lemma 2
``, and Lemma 3 ``) hold unconditionally as stated. Below we record
two minor proof-step and definitional discrepancies encountered while formalizing the compiled
preprint (`main.tex`, `arXiv:2103.00770v1`), together with their
compiling Lean counterexamples and repairs.

### 1. Connectedness in the second phase of the reduction construction (`main.tex`, Section 3 ``, lines 531–545)

- **Source location**: `arXiv:2103.00770v1`, Section 3 (*Proof of Theorem 1 — Estimate for
  reduction*), equations `(3.6)`–`(3.7)`, lines 531–545 of `main.tex`.
- **Statement in source**: Assuming the event
  $$E_3(H) := E_{\mathrm{odd}}(H) \cap E_{\mathrm{con}}(H) \cap E_{\mathrm{good}}(H) \cap E_{\mathrm{cliq}}(H^c),$$
  the proof first deletes a maximal matching $M_1$ of edges inside the odd-degree vertex set
  $\mathcal{T}$ of $H$ to form a connected graph $F_{\mathrm{mod}}$ whose unmarked odd-degree
  vertices form an independent set $I = \{w_1, \ldots, w_y\}$. Pairing $I$ into
  $\{w_{2i-1}, w_{2i}\}$ and selecting a common neighbor $s_{2i-1, 2i}$ in $H$ for each pair, line
  540 removes $(w_1, s_{12})$ and $(w_2, s_{12})$ from $F_{\mathrm{mod}}$ to form $F_{\mathrm{new}}$
  and argues that by $E_{\mathrm{good}}(H)$, $s_{12}$ and $w_1$ share a common neighbor $b_1 \notin I$
  in $H$, concluding: *"Therefore the edges $(b_1, s_{12})$ and $(b_1, w_1)$ are present in the
  graph $F_{\mathrm{new}}$ as well ... and so $F_{\mathrm{new}}$ remains connected."*
- **Note**: Because $I$ is an independent set in $H$ and $b_1$ is adjacent to
  $w_1 \in I$, we indeed have $b_1 \notin I$ and $(b_1, w_1) \in E(F_{\mathrm{new}})$. However, both
  $b_1$ and $s_{12}$ lie outside $I$, so $(b_1, s_{12})$ can belong to the matching $M_1$ already
  deleted in the first phase when forming $F_{\mathrm{mod}}$. When $E_{\mathrm{good}}(H)$ only
  guarantees a single common neighbor, deleting $\{(w_1, s_{12}), (w_2, s_{12})\}$ can isolate
  $s_{12}$ and disconnect $F_{\mathrm{new}}$.
- **Compiling Lean counterexample**: In `Papers/arxiv_2103_00770/DeterministicEdits.lean`,
  `Papers.arxiv_2103_00770.reductionStepCounterexample` and
  `Papers.arxiv_2103_00770.reductionStepCounterexample_disproves_single_common_neighbor_step`
  construct an explicit $6$-vertex simple graph $H$ on `Fin 6` with edge set
  $\{\{0,1\}, \{0,2\}, \{0,3\}, \{1,2\}, \{1,3\}, \{1,4\}, \{1,5\}, \{2,4\}, \{3,5\}\}$ satisfying
  all four conditions of $E_3(H)$ simultaneously ($H$ is connected, every pair of distinct vertices
  shares a common neighbor in $H$, $T = 4 \in [3 - 6^{1/2 + \varepsilon}, 3 + 6^{1/2 + \varepsilon}]$
  for all $\varepsilon > 0$, and $\omega(H^c) = 3 \le 2\sqrt{6}\log 6$). Its odd-degree set is
  $\mathcal{T} = \{0, 1, 2, 3\}$; removing the maximal matching $M_1 = \{\{0, 1\}\}$ on $\mathcal{T}$
  leaves the independent set $I = \{2, 3\}$ with common neighbor $s_{12} = 0$, vertex $1 \notin I$ is
  the unique common neighbor of $0$ and $2$ in $H$, the edge $\{1, 0\}$ is absent from
  $F_{\mathrm{new}}$, and $F_{\mathrm{new}}$ is disconnected (vertex $0$ has degree $0$).
- **Formalization**: Strengthening the internal common-neighbor event in the reduction step to
  `Papers.arxiv_2103_00770.twoCommonNeighborsEvent` (every pair of distinct vertices has at least
  two common neighbors in $H$) repairs the deterministic bound
  (`Papers.arxiv_2103_00770.eulerianRedNum_bounds_of_events`): since $M_1$ is a matching, at most
  one of two distinct common neighbors $b_1, b_2$ of $(w_a, s_i)$ can satisfy $\{b, s_i\} \in M_1$,
  so at least one retains both $\{w_a, b\}$ and $\{b, s_i\}$ in $G_{\mathrm{mod}}$. Under the
  standing edge-probability bound `(1.1)`,
  `Papers.arxiv_2103_00770.twoCommonNeighborsEvent_prob_ge` shows that this event holds with
  probability at least $1 - e^{-(\log n)^2}$, so both `(3.7)`
  (`Papers.arxiv_2103_00770.eulerianRedEvent_prob_ge`) and Theorem 1
  (`Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge`) hold unchanged.

### 2. Vertex coverage in the definition of Eulerian circuits (`main.tex`, Section 1 ``, line 316, and Section 3, line 503)

- **Source location**: `arXiv:2103.00770v1`, Section 1 (*Eulerian edit numbers*, line 316)
  and Section 3 (*Proof of Theorem 1*, line 503).
- **Statement in source**: Line 316 defines a circuit $\mathcal{W} = (u_1, \ldots, u_t)$ ($t \ge 3$),
  defines $\mathcal{W}$ to be an Eulerian circuit if each edge of $G$ occurs once in $\mathcal{W}$,
  defines $G$ to be Eulerian if it contains an Eulerian circuit, and immediately states *"By
  definition any Eulerian graph is connected and contains at least three edges."* Line 503 states
  *"a graph $\Gamma$ is Eulerian if and only if $\Gamma$ is connected and each vertex in $\Gamma$
  has even degree (Theorem 1.2.26, pp. 27, West (2001))."*
- **Formalization note**: In West (2001, Theorem 1.2.26, p. 27), a graph with an edge-covering
  closed trail may contain isolated vertices (it has *at most one nontrivial component* and all even
  degrees). Without requiring $\mathcal{W}$ to visit every vertex of $V$, adding an isolated vertex
  to $K_3$ produces a $4$-vertex disconnected graph whose three edges still appear once in a
  length-$3$ circuit (`Papers.arxiv_2103_00770.fin_four_edge_circuit_not_connected` in
  `Papers/arxiv_2103_00770/Defs.lean`; see also
  `Papers.arxiv_2103_00770.fin_one_connected_even_not_eulerian` on `Fin 1` where $0 < 3$ edges).
- **Resolution**: `Papers.arxiv_2103_00770.IsEulerianGraph` models the paper's intended spanning
  Eulerian circuit property (`p.IsCircuit ∧ p.edgeSet = G.edgeSet ∧ ∀ v, v ∈ p.support`), under
  which every Eulerian graph is connected with at least three edges and, for $|V| \ge 2$, is
  characterized by connectedness and even vertex degrees
  (`Papers.arxiv_2103_00770.isEulerianGraph_iff_connected_and_even_degree`).
  In addition, `Papers.arxiv_2103_00770.HasEdgeEulerianCircuit` and
  `Papers.arxiv_2103_00770.edgeEulerianEditEvent_prob_ge` verify that Theorem 1 holds with the
  identical deviation bound under the unaugmented edge-only circuit definition as well.

## Source & Attribution

- **Title**: Deviation estimates for Eulerian edit numbers of random graphs
- **Author**: Ghurumuruhan Ganesan (Institute of Mathematical Sciences, HBNI, Chennai)
- **Source**: https://arxiv.org/abs/2103.00770 (formalized version: `arXiv:2103.00770v1`,
  submitted 2021-03-01)
- **Copyright**: Copyright © 2021 Ghurumuruhan Ganesan (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/ ; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or
  representations of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2103_00770.lean` and
  `Papers/arxiv_2103_00770/*.lean`) and companion documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2103.00770v1`, translating the paper's
  definitions, lemmas, and main theorem into machine-checked Lean 4 proofs. No endorsement by or
  affiliation with the original author is implied.

## Mathematical Scope

Every definition, lemma, and theorem of the compiled preprint `arXiv:2103.00770v1` is formalized
unconditionally under standard Lean axioms (no custom axioms, no `megatheorem` imports, and no
open-conjecture hypotheses):

1. **Eulerian circuits and edit numbers (Section 1)**:
   For a simple graph $G$ on a vertex set $V$, `Papers.arxiv_2103_00770.IsEulerianGraph` models the
   existence of a spanning Eulerian circuit of length at least $3$
   (`Papers.arxiv_2103_00770.HasEdgeEulerianCircuit` tracks the non-spanning edge-only circuit
   variant). Recursive $k$-edit graphs (`Papers.arxiv_2103_00770.IsOneEditGraph`,
   `Papers.arxiv_2103_00770.IsKEditGraph`) define the Eulerian edit number
   $N_{\mathrm{edit}}(G)$ (`Papers.arxiv_2103_00770.eulerianEditNum`), while Eulerian supergraphs
   and nonempty Eulerian subgraphs define extendability, reducibility, $N_{\mathrm{ext}}(G)$
   (`Papers.arxiv_2103_00770.eulerianExtNum`), and $N_{\mathrm{red}}(G)$
   (`Papers.arxiv_2103_00770.eulerianRedNum`), including the Section 1 bound
   $N_{\mathrm{edit}}(G) \le |E(G)| + |V|$ for $|V| \ge 3$ and the degree-parity lower bounds
   $|V_{\mathrm{odd}}(G)| \le 2 N_{*}(G)$.
2. **Odd-degree vertex moments and structural events in $G(n, p)$ (Section 2)**:
   - *Lemma 2 (``)*
     (`Papers.arxiv_2103_00770.oddDegreeCount_mean_and_central_moment_bound`):
     For every even integer $q \ge 2$, in the edge-probability regime
     $\frac{(\log n)^2}{n} \le p \le 1 - \frac{(\log n)^2}{n}$, the expected number $\mu$ of
     odd-degree vertices $T$ in $G(\mathrm{Fin}\,n, p)$ satisfies $|\mu - \frac{n}{2}| \le n^{-q}$
     and the central moment satisfies $\mathbb{E}[(T - \mu)^q] \le D(q) \, n^{q / 2}$.
   - *Lemma 3 (``)*
     (`Papers.arxiv_2103_00770.randomGraph_structural_events_prob_ge`,
     `Papers.arxiv_2103_00770.connectedEvent_prob_ge`,
     `Papers.arxiv_2103_00770.oddDegreeEvent_prob_ge`,
     `Papers.arxiv_2103_00770.commonNeighborEvent_inter_compl_prob_ge`,
     `Papers.arxiv_2103_00770.cliqueBoundEvent_inter_compl_prob_ge`): Under
     $\frac{(\log n)^2}{\sqrt{n}} \le p \le 1 - \frac{(\log n)^2}{\sqrt{n}}$ (and under the weaker
     $\frac{(\log n)^2}{n}$ bound for parts `(i)` and `(ii)`), high-probability estimates hold for
     connectedness, odd-degree concentration within $\frac{n}{2} \pm n^{1/2 + \varepsilon}$, common
     neighbors in $H$ and $H^c$, and maximum clique size $\le 2\sqrt{n}\log n$ in $H$ and $H^c$.
3. **Deterministic edit bounds and main deviation theorem (Sections 1 & 3)**:
   - Deterministic constructions establish $N_{\mathrm{edit}}(H) = T / 2$
     (`Papers.arxiv_2103_00770.eulerianEditNum_eq_half_oddDegreeCount`),
     $T / 2 \le N_{\mathrm{ext}}(H) \le T / 2 + \omega(H)$
     (`Papers.arxiv_2103_00770.eulerianExtNum_bounds_of_events`), and
     $T / 2 \le N_{\mathrm{red}}(H) \le T / 2 + \omega(H^c)$
     (`Papers.arxiv_2103_00770.eulerianRedNum_bounds_of_events`, using two common neighbors; see
     `## Formalization Notes`).
   - *Theorem 1 (``)* (`Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge`,
     `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge_of_fintype`, and
     `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge_of_iid_bernoulli`): For all $\eta > 0$
     and $r > 0$, there exists $n_0(\eta, r) \ge 1$ such that for all $n \ge n_0$ and all $p$
     satisfying $\frac{(\log n)^2}{\sqrt{n}} \le p \le 1 - \frac{(\log n)^2}{\sqrt{n}}$, the event
     that $H$ is Eulerian editable, extendable, and reducible with $N_{\mathrm{edit}}(H)$,
     $N_{\mathrm{ext}}(H)$, and $N_{\mathrm{red}}(H)$ all in
     $[\frac{n}{4} - n^{1/2 + \eta}, \frac{n}{4} + n^{1/2 + \eta}]$ has probability at least
     $1 - n^{-r}$, proved both directly on Mathlib's `G(Fin n, p)` and for any probability space
     $(\Omega, \mathcal{F}, \mathbb{P})$ carrying i.i.d. $\{0, 1\}$ $\mathrm{Bernoulli}(p)$ edge
     indicators (`Papers.arxiv_2103_00770.IsIIDBernoulliEdgeFamily`), together with the Section 1
     edge-count comparison (`Papers.arxiv_2103_00770.edgeCount_ge_rpow_three_halves_prob_ge`:
     $\binom{n}{2} p \ge n^{3/2} \log n$ and $\mathbb{P}(|E(H)| \ge n^{3/2}) \ge 1 - n^{-r}$).

## Section-to-Module Mapping

| Paper section (`arXiv:2103.00770v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1 Introduction & Eulerian edit numbers (``, ``) | `Papers/arxiv_2103_00770/Defs.lean` | `Papers.arxiv_2103_00770.IsEulerianGraph`, `Papers.arxiv_2103_00770.IsKEditGraph`, `Papers.arxiv_2103_00770.eulerianEditNum`, `Papers.arxiv_2103_00770.eulerianExtNum`, `Papers.arxiv_2103_00770.eulerianRedNum`, `Papers.arxiv_2103_00770.eulerianEditNum_le_ncard_edgeSet_add_card`, `Papers.arxiv_2103_00770.eulerianEditEvent` |
| §1 i.i.d. Bernoulli model & §2 Preliminaries (`` `(i),(iii),(iv)`) | `Papers/arxiv_2103_00770/GraphEvents.lean` | `Papers.arxiv_2103_00770.IsIIDBernoulliEdgeFamily`, `Papers.arxiv_2103_00770.map_fromEdgeIndicators_eq_binomialRandom`, `Papers.arxiv_2103_00770.connectedEvent_prob_ge`, `Papers.arxiv_2103_00770.commonNeighborEvent_inter_compl_prob_ge`, `Papers.arxiv_2103_00770.twoCommonNeighborsEvent_prob_ge`, `Papers.arxiv_2103_00770.cliqueBoundEvent_inter_compl_prob_ge` |
| §2 Preliminaries (``, ``, ``) | `Papers/arxiv_2103_00770/OddDegreeMoments.lean` | `Papers.arxiv_2103_00770.odd_degree_prob_binomialRandom`, `Papers.arxiv_2103_00770.integral_oddDegreeCount_binomialRandom`, `Papers.arxiv_2103_00770.oddDegreeCount_mean_and_central_moment_bound` |
| §3 Deterministic edit, extension & reduction bounds (``) | `Papers/arxiv_2103_00770/DeterministicEdits.lean` | `Papers.arxiv_2103_00770.eulerianEditNum_eq_half_oddDegreeCount`, `Papers.arxiv_2103_00770.eulerianExtNum_bounds_of_events`, `Papers.arxiv_2103_00770.eulerianRedNum_bounds_of_events`, `Papers.arxiv_2103_00770.reductionStepCounterexample` |
| §2 `` `(ii)` & §1 / §3 Main deviation estimates (``, ``) | `Papers/arxiv_2103_00770/DeviationEstimates.lean` | `Papers.arxiv_2103_00770.oddDegreeEvent_prob_ge`, `Papers.arxiv_2103_00770.randomGraph_structural_events_prob_ge`, `Papers.arxiv_2103_00770.min_eulerian_events_prob_ge`, `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge`, `Papers.arxiv_2103_00770.eulerianEditEvent_prob_ge_of_iid_bernoulli`, `Papers.arxiv_2103_00770.edgeEulerianEditEvent_prob_ge`, `Papers.arxiv_2103_00770.edgeCount_ge_rpow_three_halves_prob_ge`, `Papers.arxiv_2103_00770.exists_intended_domain_witness` |
| Public umbrella | `Papers/arxiv_2103_00770.lean` | Re-exports all modules above |
