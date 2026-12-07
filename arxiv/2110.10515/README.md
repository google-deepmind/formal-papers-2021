# Planar Turán Number of Double Stars (`arXiv:2110.10515v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Debarun Ghosh, Ervin Győri, Addisu Paulos, and Chuanqi Xiao,
*"Planar Tur\'an Number of Double Stars"* (`arXiv:2110.10515v3`, 2021).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing
Debarun Ghosh, Ervin Győri, Addisu Paulos, and Chuanqi Xiao,
*"Planar Tur\'an Number of Double Stars"* (`arXiv:2110.10515v3`, 2021), along with
their compiling Lean 4 counterexample witnesses and sharp amended statements.

### 1. Theorem 1(v) (`\label{doublestarsmain}`, `main.tex`, line 164)

- **Compiled source statement (`arXiv:2110.10515v3`)**:
  For $n \ge 3$, $\frac{5}{2}n - 5 \le \mathrm{ex}_{\mathcal{P}}(n, S_{3,3}) \le \frac{5}{2}n - 2$.
- **Note**:
  In Section 6 (`main.tex`, lines 1014–1016), the authors construct $G_n$ by joining two apex
  vertices to every vertex of a maximum matching on $n - 2$ vertices, noting explicitly that
  $e(G_n) = \frac{5}{2}n - 5$ when $n$ is even and $e(G_n) = \frac{5}{2}n - \frac{11}{2} =
  \lfloor \frac{5}{2}n \rfloor - 5$ when $n$ is odd. Because $\mathrm{ex}_{\mathcal{P}}(n, S_{3,3})$
  is an integer while $\frac{5}{2}n - 5 \in \mathbb{Z} + \frac{1}{2}$ for odd $n$, the unfloored
  lower bound $\frac{5}{2}n - 5 \le \mathrm{ex}_{\mathcal{P}}(n, S_{3,3})$ would require
  $\mathrm{ex}_{\mathcal{P}}(n, S_{3,3}) \ge \frac{5}{2}n - \frac{9}{2}$ for odd $n$. While this
  holds for $n \in \{3, 5, 7, 9\}$, at $n = 11$ (as also reflected in Conjecture 2, `main.tex`,
  lines 2131–2141) no $11$-vertex $S_{3,3}$-free planar graph has $23$ edges:
  $\mathrm{ex}_{\mathcal{P}}(11, S_{3,3}) = 22 < 22.5 = \frac{5}{2} \cdot 11 - 5$.
- **Compiling Lean counterexample witness**:
  - `Papers.«arxiv-2110.10515».card_edgeFinset_le_22_of_card_11`
    (`Papers/arxiv-2110.10515/ErrataWitnesses.lean`): proves that every $11$-vertex
    `(doubleStar 3 3)`-free topologically planar simple graph has at most $22$ edges.
  - `Papers.«arxiv-2110.10515».planarExtremalNumber_11_doubleStar_3_3_eq_22` and
    `Papers.«arxiv-2110.10515».doublestarsmain_v_erratum_n11`
    (`Papers/arxiv-2110.10515/ErrataWitnesses.lean`): prove
    `planarExtremalNumber 11 (doubleStar 3 3) = 22` and
    `(planarExtremalNumber 11 (doubleStar 3 3) : ℝ) < 5 / 2 * (11 : ℝ) - 5`.
- **Sharp amended statements**:
  - `Papers.«arxiv-2110.10515».theorem_doublestarsmain_v_even` (`Papers/arxiv-2110.10515/S33.lean`):
    proves the literal bound $\frac{5}{2}n - 5 \le \mathrm{ex}_{\mathcal{P}}(n, S_{3,3}) \le
    \frac{5}{2}n - 2$ for all even $n \ge 4$.
  - `Papers.«arxiv-2110.10515».theorem_doublestarsmain_v_repaired`
    (`Papers/arxiv-2110.10515/S33.lean`): proves the sharp floored bound
    $\lfloor \frac{5}{2}n \rfloor - 5 \le \mathrm{ex}_{\mathcal{P}}(n, S_{3,3}) \le
    \frac{5}{2}n - 2$ for all $n \ge 3$ (matching Section 6's odd-$n$ construction count
    $\frac{5}{2}n - \frac{11}{2}$).

### 2. Claim 18 (`\label{cm1}`, `main.tex`, lines 2421–2423)

- **Compiled source statement (`arXiv:2110.10515v3`)**:
  "$G_n$ is an $S_{3,5}$-free planar graph containing $\frac{8}{3}n$ edges."
- **Note**:
  In Section 8 (`main.tex`, lines 2224–2349), for $n$ divisible by $3$ ($m = n / 3 \ge 1$), the
  nested-triangle planar graph $Q_n$ on $\{a_j, b_j, c_j : 1 \le j \le m\}$ has
  $3m + 3(m - 1) = 2n - 3$ edges, and the cross-edge set
  $R = \bigcup_{1 \le j \le m,\, 3 \mid j} R_j$ adds $6$ new edges for each multiple of $3$ in
  $\{1, \dots, m\}$, i.e. $6\lfloor m / 3 \rfloor = 6\lfloor n / 9 \rfloor$ edges. Hence the exact
  edge count of $G_n$ is $e(G_n) = 2n - 3 + 6\lfloor n / 9 \rfloor$, which equals
  $\frac{8}{3}n - 3$ when $9 \mid n$ and satisfies $e(G_n) \le \frac{8}{3}n - 3 < \frac{8}{3}n$ for
  every $n \ge 3$ divisible by $3$. (In the proof on line 2427, the authors write
  $e(G_n) \approx \frac{1}{2}(6 \cdot (n/3) + 5 \cdot (2n/3)) = 8n/3$, omitting the boundary deficit
  from the outer and inner triangles $\{a_1, b_1, c_1\}$ and $\{a_{n/3}, b_{n/3}, c_{n/3}\}$ and
  any remainder mod $9$.) In particular, for $n = 9$, $e(G_9) = 21 < 24 = \frac{8}{3} \cdot 9$.
- **Compiling Lean counterexample witness**:
  - `Papers.«arxiv-2110.10515».claim_cm1_erratum_n9`
    (`Papers/arxiv-2110.10515/ErrataWitnesses.lean`): proves that `gnGraph (9 / 3)` has $9$
    vertices, is topologically planar and `(doubleStar 3 5)`-free, and has exact edge count
    `(gnGraph (9 / 3)).edgeFinset.card = 21`, with
    `((gnGraph (9 / 3)).edgeFinset.card : ℝ) < 8 / 3 * (9 : ℝ)`.
- **Sharp amended statement**:
  - `Papers.«arxiv-2110.10515».claim_cm1_repaired`
    (`Papers/arxiv-2110.10515/Conclusions.lean`): proves that for every $n \ge 3$ with $3 \mid n$,
    `gnGraph (n / 3)` is an $n$-vertex, topologically planar, `(doubleStar 3 5)`-free simple graph
    with exact edge count $2n - 3 + 6\lfloor n / 9 \rfloor$, yielding
    $2n - 3 + 6\lfloor n / 9 \rfloor \le \mathrm{ex}_{\mathcal{P}}(n, S_{3,5})$ (and hence the
    asymptotic lower bound $\frac{8}{3}n - O(1)$).

## Source & Attribution

- **Title**: *Planar Tur\'an Number of Double Stars*
- **Author(s)**: Debarun Ghosh, Ervin Győri, Addisu Paulos, Chuanqi Xiao
- **Copyright**: Copyright © 2021 Debarun Ghosh, Ervin Győri, Addisu Paulos, Chuanqi Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.10515 (`arXiv:2110.10515v3`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, structural claims, extremal constructions, main-theorem
parts, open-conjecture predicates, and statement-discrepancy witnesses of `arXiv:2110.10515v3`
are formalized inside `namespace Papers.«arxiv-2110.10515»` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms.

Every result is stated directly on canonical shared graph-theoretic carriers:
- `SimpleGraph` and `SimpleGraph.doubleStar` (`S_{m,n}`),
- `SimpleGraph.IsTopologicallyPlanar`, `SimpleGraph.IsOuterplanar`, and `SimpleGraph.IsMinor`,
- `SimpleGraph.planarExtremalNumber` ($\mathrm{ex}_{\mathcal{P}}(n, F)$),
- `SimpleGraph.icosahedronGraph` (Section 8 lower bound for $S_{3,4}$).

Two minor statement discrepancies in `arXiv:2110.10515v3` are documented in `## Formalization Notes` together
with compiling disproof witnesses and sharp amended statements:
1. **Theorem 1(v)** (`main.tex`, line 164): the unfloored lower bound
   $\frac{5}{2}n - 5 \le \mathrm{ex}_{\mathcal{P}}(n, S_{3,3})$ holds for all even $n \ge 4$
   (`theorem_doublestarsmain_v_even`) and odd $n \in \{3, 5, 7, 9\}$, whereas at $n = 11$ one has
   $\mathrm{ex}_{\mathcal{P}}(11, S_{3,3}) = 22 < 22.5$ (`doublestarsmain_v_erratum_n11`). The
   sharp floored bound $\lfloor \frac{5}{2}n \rfloor - 5 \le \mathrm{ex}_{\mathcal{P}}(n, S_{3,3})
   \le \frac{5}{2}n - 2$ holds for all $n \ge 3$ (`theorem_doublestarsmain_v_repaired`, matching
   the odd-$n$ edge count $\frac{5}{2}n - \frac{11}{2}$ in Section 6).
2. **Claim 18 (`\label{cm1}`)** (`main.tex`, lines 2421–2423): the Section 8 planar $S_{3,5}$-free
   graph $G_n$ ($3 \mid n$, $n \ge 3$) has exact edge count $2n - 3 + 6\lfloor n / 9 \rfloor$
   (`claim_cm1_repaired`, giving the asymptotic lower bound $\frac{8}{3}n - O(1)$ indicated by
   $e(G_n) \approx \frac{8}{3}n$ in the paper's proof) rather than literally $\frac{8}{3}n$
   (`claim_cm1_erratum_n9`, $e(G_9) = 21 < 24$).

The four open extremal problems posed in Section 8 (`Conjectures 1–4`) are formalized as `Prop`
predicates (`conjecture1S24`, `conjecture2S33`, `conjecture3S34`, `conjecture4S35`), accompanied
by unconditional proofs of the paper's companion lower-bound constructions
(`conjecture1_lower_bound`, `conjecture3_lower_bound`, `claim_cm1_repaired`).

## Section-to-Module Mapping

| Paper section | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Umbrella & combined Theorem 1 | `Papers/arxiv-2110.10515.lean` | `theorem_doublestarsmain` |
| Section 1: Notation & shared helpers | `Papers/arxiv-2110.10515/Defs.lean` | `outerEdgeCount`, `innerEdgeCount`, `cutEdgeCount`, `cauchy_schwarz_edge_bound`, `card_common_adj_component_le_two` |
| Section 2: $\mathrm{ex}_{\mathcal{P}}(n, S_{2,2})$ (Theorem 1(i)) | `Papers/arxiv-2110.10515/S22.lean` | `lemma_mm3`, `lemma_mm12`, `claim_mms2`, `claim_three_4_4_matchings`, `theorem_doublestarsmain_i_upper`, `theorem_doublestarsmain_i_lower`, `theorem_doublestarsmain_i` |
| Section 3: $\mathrm{ex}_{\mathcal{P}}(n, S_{2,3})$ (Theorem 1(ii)) | `Papers/arxiv-2110.10515/S23.lean` | `theorem_2_3_upper_graph`, `theorem_doublestarsmain_ii_lower`, `theorem_doublestarsmain_ii_upper`, `theorem_doublestarsmain_ii` |
| Section 4: $\mathrm{ex}_{\mathcal{P}}(n, S_{2,4})$ (Theorem 1(iii)) | `Papers/arxiv-2110.10515/S24.lean` | `lemma_two_cut_s24`, `claim_deg7_s24`, `claim_deg6_s24`, `claim_5_5_s24`, `theorem_2_4_upper_all`, `theorem_doublestarsmain_iii` |
| Section 5: $\mathrm{ex}_{\mathcal{P}}(n, S_{2,5})$ (Theorem 1(iv)) | `Papers/arxiv-2110.10515/S25.lean` | `claim_deg8_s25`, `claim_deg7_s25`, `claim_6_6_s25`, `theorem_2_5_upper_graph`, `theorem_doublestarsmain_iv` |
| Section 6: $\mathrm{ex}_{\mathcal{P}}(n, S_{3,3})$ lower bound | `Papers/arxiv-2110.10515/S33Lower.lean` | `s33LowerGraph`, `theorem_doublestarsmain_v_lower_even`, `theorem_doublestarsmain_v_lower_repaired` |
| Section 6: $\mathrm{ex}_{\mathcal{P}}(n, S_{3,3})$ claims & Lemma 4 (`\label{cm5}`) | `Papers/arxiv-2110.10515/S33EdgeClaims.lean`, `S33Minor.lean`, `S33CaseA0.lean`, `S33.lean` | `claim_clm1`, `claim_clm6_6`, `claim_clm5_6`, `claim_clm4_6`, `lemma_cm5`, `theorem_doublestarsmain_v_upper`, `theorem_doublestarsmain_v_even`, `theorem_doublestarsmain_v_repaired` |
| Section 7: $\mathrm{ex}_{\mathcal{P}}(n, S_{3,4})$ (Theorem 1(vi)) | `Papers/arxiv-2110.10515/S34.lean` | `claim_S34_8`, `claim_S34_7_7`, `claim_S34_6_7`, `claim_S34_5_7`, `claim_S34_6_6`, `theorem_doublestarsmain_vi` |
| Section 8: Conclusions, Conjectures 1–4 & $G_n$ | `Papers/arxiv-2110.10515/Conclusions.lean` | `conjecture1S24`–`conjecture4S35`, `conjecture1_lower_bound`, `conjecture3_lower_bound`, `qnGraph`, `gnGraph`, `card_edgeFinset_gnGraph`, `claim_cm1_repaired` |
| Statement-discrepancy witnesses (`n = 11`, `n = 9`) | `Papers/arxiv-2110.10515/ErrataN11Helpers.lean`, `ErrataN11L0.lean`, `ErrataWitnesses.lean` | `card_edgeFinset_le_22_of_card_11`, `planarExtremalNumber_11_doubleStar_3_3_eq_22`, `doublestarsmain_v_erratum_n11`, `claim_cm1_erratum_n9` |
