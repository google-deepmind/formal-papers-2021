# Nordhaus-Guddum Type Results for the Steiner Gutman Index of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, lemma, proposition, theorem, corollary, and extremal example in `arXiv:2107.05742`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2107_05742`.

## Formalization Notes

The notes below record statement discrepancies and normalization conventions encountered while formalizing `arXiv:2107.05742` (`main.tex`). Every amended statement is accompanied by a machine-checked counterexample on canonical `SimpleGraph` carriers satisfying all standing hypotheses of the corresponding section.

### Normalization Convention: Classical Gutman Index (`main.tex`, lines 240 and 250)

In Section 1 (`line 240`), the classical Gutman index is displayed as an ordered sum $\sum_{u,v \in V(G)} \deg_G(u)\deg_G(v)d_G(u,v)$, whereas `line 250` states that $\mathrm{SGut}_2(G) = \mathrm{Gut}(G)$ because $\mathrm{SGut}_k(G)$ sums over unordered $k$-subsets $S \subseteq V(G)$. Following standard unordered-pair convention (matching `SimpleGraph.wienerIndex` and `line 250`), `gutmanIndex` (`Defs.lean`) sums over unordered 2-element subsets so that `steinerGutmanIndex_two_eq_gutmanIndex` holds identically, while `two_mul_gutmanIndex` relates $2 \cdot \mathrm{Gut}(G)$ to the ordered double sum.

### 1. Lemma 2.1 (1) (``, `main.tex`, line 284; cited from Mao & Das 2018)

- **Printed statement** (`arXiv:2107.05742`, `line 284`): For $2 \le k \le n$, $\mathrm{SGut}_k(K_n) = \binom{n}{k}(n - 1)^n (k - 1)$.
- **Note**: Each $k$-subset $S \subseteq V(K_n)$ has degree product $(n - 1)^k$ rather than $(n - 1)^n$. For $K_3$ at $k = 2$, $\mathrm{SGut}_2(K_3) = \binom{3}{2} \cdot 2^2 \cdot 1 = 12$, whereas the printed formula gives $\binom{3}{2} \cdot 2^3 \cdot 1 = 24$.
- **Formalization** (`ExactFamilies.lean`): `steinerGutmanIndex_top` proves $\mathrm{SGut}_k(K_n) = \binom{n}{k}(n - 1)^k (k - 1)$ for $2 \le k \le n$, and `steinerGutmanIndex_top_fin3_two_ne_paper` verifies the $K_3, k = 2$ counterexample.

### 2. Lemma 2.1 (3) (``, `main.tex`, line 288; cited from Mao & Das 2018)

- **Printed statement** (`arXiv:2107.05742`, `line 288`): For $2 \le k \le n$, $\mathrm{SGut}_k(P_n) = 2^k (k - 1) \binom{n}{k + 1}$.
- **Note**: On $P_n$ ($n \ge 2$), $k$-subsets containing both degree-1 endpoints have degree product $2^{k - 2}$ and Steiner distance $n - 1$, contributing an additional term $2^{k - 2}(n - 1)\binom{n - 2}{k - 2}$ beyond the printed expression (for $k = n$, the printed binomial $\binom{n}{n + 1}$ vanishes whereas $\mathrm{SGut}_n(P_n) = 2^{n - 2}(n - 1) > 0$, as used on `line 461` of the paper). On $P_3$, $\mathrm{SGut}_2(P_3) = 6 \ne 4$ and $\mathrm{SGut}_3(P_3) = 4 \ne 0$.
- **Formalization** (`ExactFamilies.lean`): `steinerGutmanIndex_pathGraph` proves $\mathrm{SGut}_k(P_n) = 2^k (k - 1) \binom{n}{k + 1} + 2^{k - 2}(n - 1)\binom{n - 2}{k - 2}$ for $2 \le k \le n$, and `steinerGutmanIndex_pathGraph_three_two_ne_paper` and `steinerGutmanIndex_pathGraph_three_three_ne_paper` verify the counterexamples on $P_3$.

### 3. Proposition 2.1 (``, `main.tex`, line 332) and Example 2.1 (`lines 463–465`)

- **Printed statement** (`arXiv:2107.05742`, `line 332` and `lines 463–465`):
  1. In Proposition 2.1 (`line 332`), equality in the $\delta = 1$ pendant lower bound $k\binom{p}{k} + 2^{\max\{k - p, 1\}}(k - 1)\bigl(\binom{n}{k} - \binom{p}{k}\bigr)$ is stated to hold if and only if $G \cong P_n$ with $k = n > 3$, or $G \cong P_3$ with $k = 2$.
  2. In Example 2.1 (`lines 463–465`), for $G \cong P_n$ with $k = 2$, the paper writes $\mathrm{SGut}_2(P_n) = 6 = k\binom{p}{k} + 2^q(k - 1)\bigl(\binom{n}{k} - \binom{p}{k}\bigr)$.
- **Note**:
  1. For $G = P_3$ and $k = n = 3$ ($n = 3, p = 2, q = \max\{3 - 2, 1\} = 1$), $\mathrm{SGut}_3(P_3) = 4$ and $3\binom{2}{3} + 2^1(3 - 1)\bigl(\binom{3}{3} - \binom{2}{3}\bigr) = 4$, so $k = n = 3$ also attains equality; the strict inequality $n > 3$ in the $k = n$ branch omits $P_3$ at $k = 3$.
  2. In Example 2.1, for $P_n$ at $k = 2$ with $n \ge 4$, neither $\mathrm{SGut}_2(P_n)$ nor the pendant bound equals $6$: for $P_4$ at $k = 2$, $\mathrm{SGut}_2(P_4) = 19$ while the pendant bound equals $12$. Equality at $k = 2$ holds only when $n = 3$.
- **Formalization** (`PendantBounds.lean`, `ExtremalExamples.lean`): `steinerGutmanIndex_eq_pendant_bound_iff_of_minDegree_eq_one` proves the exact characterization `Nonempty (G ≃g pathGraph n) ∧ (k = n ∨ (n = 3 ∧ k = 2))` for $n \ge 3$ and $2 \le k \le n$, `steinerGutmanIndex_pathGraph_three_three_eq_pendant_bound` verifies equality on $P_3$ at $k = 3$, and `steinerGutmanIndex_pathGraph_four_two_ne_six` verifies $\mathrm{SGut}_2(P_4) = 19 \ne 6$ (with pendant bound $12$).

### 4. Corollary 3.1 (``, `main.tex`, lines 686–705)

- **Printed statement** (`arXiv:2107.05742`, `lines 686–705`): Corollary 3.1 states edge-eliminated Nordhaus–Gaddum bounds for a connected graph $G$ of order $n \ge 4$, without repeating the standing hypotheses that $\overline{G}$ is connected and $2 \le k \le n$ from Theorem 3.1, and writes $s_1 = \min\{\Delta, n - \delta - 1\}$ on `line 704` in the upper bound $(n - 1)^2 \binom{n}{k} s_1^{k - 1} \ge \mathrm{SGut}_k(G) + \mathrm{SGut}_k(\overline{G})$.
- **Note**: Theorem 3.1 (`line 483`) defines $s_1 = \max\{\Delta, n - \delta - 1\}$; replacing $\max$ by $\min$ in Corollary 3.1 (1) makes the upper bound false. On $G = P_5$ at $k = 5$ (where both $P_5$ and $\overline{P_5}$ are connected, $n = 5 \ge 4$, $\delta = 1$, and $\Delta = 2$), $\mathrm{SGut}_5(P_5) + \mathrm{SGut}_5(\overline{P_5}) = 32 + 288 = 320$, whereas $\min\{2, 5 - 1 - 1\} = 2$ gives $4^2 \binom{5}{5} 2^4 = 256 < 320$ (with $\max\{2, 3\} = 3$, the bound is $16 \cdot 3^4 = 1296 \ge 320$). Moreover, connectivity of $\overline{G}$ and $2 \le k \le n$ are required just as in Theorem 3.1.
- **Formalization** (`NordhausGaddum.lean`): `steinerGutmanIndex_add_compl_cor` and `steinerGutmanIndex_mul_compl_cor` state the edge-eliminated bounds for connected $G$ and $\overline{G}$ with $2 \le k \le n$ using $\max \Delta (n - \delta - 1)$, and `pathGraph_five_cor4_1_counterexample` verifies the $P_5, k = 5$ counterexample.

### 5. Theorem 3.2 (`main.tex`, line 746, Lower-Bound Equality Characterization)

- **Printed statement** (`arXiv:2107.05742`, `line 746`): Equality in the Nordhaus–Gaddum product lower bound holds if and only if $G$ is a regular graph with $d_G(S) = d_{\overline{G}}(S) = k - 1$ for all $k$-subsets $S \subseteq V(G)$.
- **Note**: In the proof (`lines 783–785`), Cauchy–Schwarz equality over $\binom{n}{k}$ subsets is vacuous when $k = n$ (since there is only $\binom{n}{n} = 1$ subset $S = V(G)$), and the vertexwise inequality $\deg_G(v)(n - 1 - \deg_G(v)) \ge \delta(n - \delta - 1)$ (or $\Delta(n - \Delta - 1)$) holds with equality for every vertex whenever $\Delta + \delta = n - 1$ and every vertex has degree in $\{\delta, \Delta\}$. For $G = P_4$ at $k = n = 4$ (where $P_4 \cong \overline{P_4}$ are connected, $\delta = 1$, $\Delta = 2$, $\Delta + \delta = 3 = n - 1$, and $P_4$ is not regular), $\mathrm{SGut}_4(P_4) \cdot \mathrm{SGut}_4(\overline{P_4}) = 12 \cdot 12 = 144$, matching $(4 - 1)^2 \cdot 1^4 \cdot 2^4 \cdot \binom{4}{4}^2 = 144$.
- **Formalization** (`PolyaSzegoProductLower.lean`): `steinerGutmanIndex_mul_compl_eq_minDegree_bound_iff` and `steinerGutmanIndex_mul_compl_eq_maxDegree_bound_iff` prove the exact characterization (regularity at the attained bound when $k < n$, or additionally non-regular graphs at $k = n$ with $\Delta + \delta = n - 1$ and all degrees in $\{\delta, \Delta\}$), and `pathGraph_four_mul_compl_counterexample` verifies the $P_4, k = 4$ counterexample.

### 6. Theorem 3.3 (`main.tex`, line 834, Lower-Bound Equality Characterization)

- **Printed statement** (`arXiv:2107.05742`, `line 834`): Equality in the Nordhaus–Gaddum sum lower bound holds if and only if $G$ is an $((n - 1)/2)$-regular graph of odd order $n$ with $d_G(S) = d_{\overline{G}}(S) = k - 1$ for all $k$-subsets $S \subseteq V(G)$.
- **Note**: At $k = n$ with $n$ even, the single subset $S = V(G)$ satisfies $\prod_{v \in V} \deg_G(v) = \prod_{v \in V} \deg_{\overline{G}}(v)$ and $\deg_G(v)(n - 1 - \deg_G(v)) = \delta(n - \delta - 1)$ for all $v$ whenever $\Delta + \delta = n - 1$, every vertex has degree in $\{\delta, \Delta\}$, and exactly $n / 2$ vertices have degree $\delta$. On $G = P_4$ at $k = n = 4$ ($n = 4$ even, two vertices of degree $1$ and two of degree $2$), $\mathrm{SGut}_4(P_4) + \mathrm{SGut}_4(\overline{P_4}) = 12 + 12 = 24$, matching $2(4 - 1) \cdot 1^{4/2} \cdot 2^{4/2} \cdot \binom{4}{4} = 24$.
- **Formalization** (`PolyaSzegoSum.lean`): `steinerGutmanIndex_add_compl_eq_minDegree_bound_iff` and `steinerGutmanIndex_add_compl_eq_maxDegree_bound_iff` prove the exact characterization including the even-$n$, $k = n$ bi-degree balanced case, and `pathGraph_four_add_compl_counterexample` verifies the $P_4, k = 4$ counterexample.

## Source & Attribution

- **Title**: *Nordhaus-Guddum type results for the Steiner Gutman index of graphs*
- **Author(s)**: Zhao Wang, Yaping Mao, Kinkar Chandra Das, Yilun Shang
- **Copyright**: Copyright © 2021 Zhao Wang, Yaping Mao, Kinkar Chandra Das, Yilun Shang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05742 (`arXiv:2107.05742v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Graphs are formalized on `SimpleGraph V` over a universe-polymorphic vertex type `V : Type*` (`[Fintype V]` where finite sums or counts are taken), reusing `SimpleGraph.IsSteinerTree` (`PaperLib.Optimization.Combinatorial.SteinerTree`), `SimpleGraph.IsVertexConnected` (`TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`), `SimpleGraph.wienerIndex` (`PaperLib.Combinatorics.SimpleGraph.WienerIndex`), `SimpleGraph.IsRegular` (`PaperLib.Combinatorics.TopologicalIndex.Degree`), `SimpleGraph.minDegree_compl` and `SimpleGraph.maxDegree_compl` (`PaperLib.Combinatorics.TopologicalIndex.Revan`), `SimpleGraph.pathGraph` (`TauCeti.Combinatorics.SimpleGraph.PathGraph`), `SimpleGraph.completeEquipartiteGraph` (`Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite`), and `SimpleGraph.cycleGraph` (`Mathlib.Combinatorics.SimpleGraph.CycleGraph`).
- **Generalizations**:
  - `minDegree_bound_le_steinerGutmanIndex` (`DegreeBounds.lean`) proves the minimum-degree lower bound $2m(k - 1)\binom{n - 1}{k - 1}\delta^{k - 1} / k \le \mathrm{SGut}_k(G)$ for every connected graph with $2 \le k \le n$, without requiring $n \ge 3$ or $\delta \ge 2$ (stated in Proposition 2.1 for $\delta \ge 2$).
  - Individual branch theorems in `NordhausGaddum.lean` (`steinerGutmanIndex_add_compl_ge_minDegree_compl`, `steinerGutmanIndex_add_compl_ge_of_maxDegree_eq_sub_two`, `steinerGutmanIndex_add_compl_ge_of_minDegree_eq_one`, `steinerGutmanIndex_mul_compl_ge_minDegree_compl`, `steinerGutmanIndex_mul_compl_ge_of_maxDegree_eq_sub_two`, `steinerGutmanIndex_mul_compl_ge_of_minDegree_eq_one`) omit unused $\delta \ge 2$ or $\Delta \le n - 3$ hypotheses where the underlying minimum-degree bound holds unconditionally, while `steinerGutmanIndex_add_compl_ge_piecewise`, `steinerGutmanIndex_mul_compl_ge_piecewise`, `steinerGutmanIndex_add_compl_cor`, and `steinerGutmanIndex_mul_compl_cor` preserve the paper's four-branch piecewise formulation.
- **Statement discrepancies**: Six statement discrepancies in the compiled preprint (in Lemma 2.1, Proposition 2.1 / Example 2.1, Corollary 3.1, Theorem 3.2, and Theorem 3.3), together with a convention note on the normalization of $\mathrm{Gut}(G)$, are documented with verified counterexamples in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Sec. 1 Steiner distance $d_G(S)$ | `SteinerDist.lean` | `steinerDist`, `steinerDist_eq_sInf_isSteinerTree`, `exists_isSteinerTree_card_edgeFinset'_eq`, `forall_steinerDist_eq_iff_isVertexConnected` |
| Sec. 1 $\mathrm{SW}_k$, $\mathrm{SDD}_k$, $\mathrm{Gut}$, $\mathrm{SGut}_k$ | `Defs.lean` | `steinerWienerIndex`, `steinerWienerIndex_two_eq_wienerIndex`, `steinerDegreeDistance`, `gutmanIndex`, `two_mul_gutmanIndex`, `steinerGutmanIndex`, `steinerGutmanIndex_two_eq_gutmanIndex`, `pendantCount` |
| Lemma 2.1 (``) | `ExactFamilies.lean` | `steinerGutmanIndex_top`, `steinerGutmanIndex_starGraph`, `steinerGutmanIndex_pathGraph` (+ counterexamples `steinerGutmanIndex_top_fin3_two_ne_paper`, `steinerGutmanIndex_pathGraph_three_two_ne_paper`, `steinerGutmanIndex_pathGraph_three_three_ne_paper`) |
| Lemma 2.2 (``) | `DegreeBounds.lean` | `steinerGutmanIndex_le_pow_two_mul_card_edgeFinset`, `two_mul_card_edgeFinset_mul_le_steinerGutmanIndex_of_two_le_minDegree`, `card_sub_one_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one` |
| Proposition 2.1 (``, upper & $\delta \ge 2$) | `DegreeBounds.lean` | `steinerGutmanIndex_le_maxDegree_bound`, `steinerGutmanIndex_eq_maxDegree_bound_iff`, `minDegree_bound_le_steinerGutmanIndex`, `steinerGutmanIndex_eq_minDegree_bound_iff_of_two_le_minDegree` |
| Proposition 2.1 (``, $\delta = 1$) | `PendantBounds.lean` | `pendant_bound_le_steinerGutmanIndex_of_minDegree_eq_one`, `card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one`, `steinerGutmanIndex_eq_pendant_bound_iff_of_minDegree_eq_one`, `steinerGutmanIndex_pathGraph_three_three_eq_pendant_bound` |
| Example 2.1, Example 3.1, Example 3.2 | `ExtremalExamples.lean` | `steinerGutmanIndex_top_card_eq`, `steinerGutmanIndex_completeEquipartiteGraph_two_three_eq_minDegree_bound`, `steinerGutmanIndex_pathGraph_card_eq_pendant_bound`, `steinerGutmanIndex_pathGraph_three_two_eq_pendant_bound`, `steinerGutmanIndex_pathGraph_four_two_ne_six`, `steinerGutmanIndex_cycleGraph_mul_compl`, `steinerGutmanIndex_cycleGraph_add_compl`, `steinerGutmanIndex_mul_compl_eq_of_isRegularOfDegree_half`, `steinerGutmanIndex_add_compl_eq_of_isRegularOfDegree_half`, `cycleGraph_five_witness` |
| Theorem 3.1 (``) & Corollary 3.1 (``) | `NordhausGaddum.lean` | `steinerGutmanIndex_add_compl_le_maxDegree_sum`, `steinerGutmanIndex_mul_compl_le_edge_maxDegree`, `steinerGutmanIndex_add_compl_ge_piecewise`, `steinerGutmanIndex_mul_compl_ge_piecewise`, `steinerGutmanIndex_ng_sharp_of_isRegularOfDegree_half`, `cycleGraph_five_th3_2_sharpness`, `steinerGutmanIndex_add_compl_cor`, `steinerGutmanIndex_mul_compl_cor`, `pathGraph_five_cor4_1_counterexample` |
| Lemma 3.1 (``, Pólya–Szegö) | `PolyaSzego.lean` | `polya_szego_inequality_finset`, `polya_szego_inequality`, `sum_mul_sq_eq_sq_mul_sq_iff` |
| Theorem 3.2 (product bounds via Pólya–Szegö) | `PolyaSzegoProductLower.lean`, `PolyaSzegoProductUpper.lean` | `steinerGutmanIndex_mul_compl_ge_of_add_le`, `steinerGutmanIndex_mul_compl_ge_of_le_add`, `steinerGutmanIndex_mul_compl_eq_minDegree_bound_iff`, `steinerGutmanIndex_mul_compl_eq_maxDegree_bound_iff`, `pathGraph_four_mul_compl_counterexample`, `steinerGutmanIndex_mul_compl_le_polya_szego`, `steinerGutmanIndex_mul_compl_eq_polya_szego_iff` |
| Theorem 3.3 (sum bounds in $n, \Delta, \delta$) | `PolyaSzegoSum.lean` | `steinerGutmanIndex_add_compl_ge_of_add_le`, `steinerGutmanIndex_add_compl_ge_of_le_add`, `steinerGutmanIndex_add_compl_eq_minDegree_bound_iff`, `steinerGutmanIndex_add_compl_eq_maxDegree_bound_iff`, `pathGraph_four_add_compl_counterexample`, `steinerGutmanIndex_add_compl_le_pow_sum`, `steinerGutmanIndex_add_compl_eq_pow_sum_iff` |
