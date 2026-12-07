# Lean 4 Formalization of `arXiv:2109.07656v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Q-index and connectivity of graphs*
- **Author(s)**: Peng-Li Zhang, Lihua Feng, Weijun Liu, Xiao-Dong Zhang
- **Copyright**: Copyright © 2021 Peng-Li Zhang, Lihua Feng, Weijun Liu, Xiao-Dong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.07656 (`arXiv:2109.07656v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all 15 numbered theorems and lemmas (Theorems 1.1–1.5, Lemmas 2.1–2.3,
and compiled Lemmas 3.1–3.7), together with Equation (1) and the cited Dirac-type minimum-degree
connectivity bound, in Zhang, Feng, Liu, and Zhang, *"The $Q$-index and connectivity of graphs"*
(`arXiv:2109.07656v1`, `main.tex`) on canonical `SimpleGraph`
spectral and connectivity types, proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

- **Spanning subgraphs vs. exact edge deletions in $\mathcal{A}_1(n, k, \delta)$ and
  $\mathcal{A}_2(n, k, \delta)$ (`main.tex:206-208`,
  `arXiv:2109.07656v1`)**:
  In `main.tex:206-208`, the families $\mathcal{A}_1(n, k, \delta)$ and $\mathcal{A}_2(n, k, \delta)$
  are written with the spanning-subgraph relation $G \subseteq A(n, k, \delta) - E'$ (and without
  repeating $E' \subseteq E(Y \cup Z)$ inside the set comprehension, though line 204 introduces $E'$
  as edges with both endpoints in $Y \cup Z$). Under that literal $\subseteq$ wording, taking
  $E' = \emptyset$ places every graph of $\mathcal{A}_2(n, k, \delta)$ (still connected of order
  $n \ge F(k, \delta)$ with minimum degree $\delta$) inside $\mathcal{A}_1(n, k, \delta)$,
  refuting Lemma 3.1 (``, `main.tex:315-319`). The public standard-Lean-axioms
  counterexample `Papers.arxiv_2109_07656.lemma31_literal_subset_counterexample`
  (`Papers/arxiv_2109_07656/MainTheorem.lean`) constructs such a graph at $(n, k, \delta) =
  (103, 3, 3)$ with $q(G) < 2(103 - 3 + 3 - 3) = 200$.
  Defining `InFamilyA1` and `InFamilyA2` (`Papers/arxiv_2109_07656/Defs.lean`) via isomorphism to
  exact edge deletions $A(n, k, \delta) - E'$ with $E' \subseteq E(Y \cup Z)$ (matching the paper's
  quadratic-form proofs at `main.tex:322,334,585,590`) restores Lemmas 3.1, 3.2, and compiled
  Lemma 3.7 (``) and yields a strictly stronger form of Theorem 1.5 (`th15`, which
  implies the literal spanning-subgraph disjunction as well).
- **Exact edge deletions in $\mathcal{M}_1(n, k)$ and $\mathcal{L}_1(n, k)$ (`main.tex:181,183`)**:
  Similarly, `InFamilyM1` and `InFamilyL1` (`HamiltonianFamilies.lean`) use exact edge deletions
  from $M_k(n)$ and $L_k(n)$ rather than $G \subseteq M_k(n) - E'$ / $L_k(n) - E'$, giving a
  strictly stronger form of Theorem 1.3 (`th13`).
- **Compiled lemma numbering and intermediate bound (`main.tex:389-400,534-543`)**:
  In `main.tex:389-400`, `` is commented out, so ``, ``,
  and `` compile as Lemmas 3.5, 3.6, and 3.7 in the PDF; the Lean declarations
  preserve the `.tex` label names (`lemma36`, `lemma37`, `lemma38`). In Subcase 2.2 of the proof
  of `` (`main.tex:534-543`), since $i \in Y_1$ is adjacent to $j \in Z_1$,
  $|N(i) \setminus N[j]| = |X| = \delta - k + 2$ rather than $\delta - k + 1$, giving numerator
  $2(\delta - k + 2)$ which remains strictly smaller than $\frac{1}{2}((\delta - k + 2)(k + 3) + 4)$
  for $k \ge 3$; the formalized proof proves the inequality directly and cleanly.

## Compiled Result Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2109_07656.*`) | Module |
| :--- | :--- | :--- |
| Section 1, Cioabă's Theorem (`main.tex:143-149`) | `theorem_1_1`, `theorem_1_1_isEdgeConnected` | `EdgeConnectivity.lean` |
| Section 1, Dirac connectivity (`main.tex:158-162`) | `dirac_isVertexConnected` | `MainTheorem.lean` |
| Theorem 1.2 (``, `main.tex:170-177`) | `th12` | `IntroAdjacencyHamilton.lean` |
| Theorem 1.3 (``, `main.tex:187-194`) | `th13` | `IntroSignlessHamiltonLk.lean` |
| Theorem 1.4 (``, `main.tex:213-220`) | `th14` | `IntroAdjacencyConnectivity.lean` |
| Theorem 1.5 (``, `main.tex:224-231`) | `th15`, `th15_iff` | `MainTheorem.lean` |
| Equation (1) (``, `main.tex:257-259`) | `signlessLap_eigenvec_sub_degree` | `ConnectivityCut.lean` |
| Lemma 2.1 (``, `main.tex:261-266`) | `lemma21` | `ConnectivityCut.lean` |
| Lemma 2.2 (``, `main.tex:269-272`) | `lemma22` | `ConnectivityCut.lean` |
| Lemma 2.3 (``, `main.tex:275-279`) | `lemma23`, `lemma23_of_le_minDegree` | `ConnectivityCut.lean` |
| Lemma 3.1 (``, `main.tex:315-319`) | `lemma31` | `SpectralBaseline.lean` |
| Lemma 3.2 (``, `main.tex:326-330`) | `lemma32` | `SpectralBaseline.lean` |
| Lemma 3.3 (``, `main.tex:345-347`) | `lemma33` | `SpectralFamily.lean` |
| Lemma 3.4 (``, `main.tex:373-375`) | `lemma34` | `SpectralFamily.lean` |
| Lemma 3.5 (``, `main.tex:406-416`) | `lemma36`, `lemma36_part1/2/3` | `SpectralFamily.lean` |
| Lemma 3.6 (``, `main.tex:466-469`) | `lemma37`, `lemma37_sub` | `SpectralUpperBound.lean` |
| Lemma 3.7 (``, `main.tex:574-578`) | `lemma38` | `SpectralUpperBound.lean` |

Witnesses and counterexample in `MainTheorem.lean`:
- `th15_extremal_witness_103`: satisfies all hypotheses of `th15` at $(103, 3, 3)$, lies in
  $\mathcal{A}_1(103, 3, 3)$, and is not $3$-vertex-connected.
- `th15_connected_witness_103`: satisfies all hypotheses of `th15` at $(103, 3, 3)$, lies outside
  $\mathcal{A}_1(103, 3, 3)$, and is $3$-vertex-connected.
- `inFamilyA2_witness_103`: satisfies all hypotheses of `lemma32` and `lemma38` at $(103, 3, 3)$,
  lies in $\mathcal{A}_2(103, 3, 3)$, and satisfies $199 < q(G) < 200$.
- `lemma37_witness_103`: satisfies all hypotheses of `lemma33`, `lemma36`, and `lemma37`
  (`IsMaximalInA2` and `IsMaxOnePerronVec`) at $(103, 3, 3)$.
- `lemma31_literal_subset_counterexample`: refutes Lemma 3.1 under the literal
  $G \subseteq A(n, k, \delta) - E'$ reading.

## Module Structure

- `Papers/arxiv_2109_07656.lean` — root export module importing all paper leaves.
- `Defs.lean` — order threshold $F(k, \delta)$, deletion threshold, $A(n, k, \delta)$, vertex
  parts $Y, X, Z$, and extremal families `InFamilyA1` / `InFamilyA2`.
- `FamilyPartitions.lean` — degree partitions $Y_1, Y_2, Z_1, Z_2$, nonemptiness of $Z_1$,
  connectedness, minimum degree, and non-$k$-connectedness on `InFamilyA1` / `InFamilyA2`.
- `ConnectivityCut.lean` — eigenvector difference identity (`lemma21`), Das upper bound
  (`lemma22`), vertex-cut clique-join embedding, `lemma23`, and edge-deletion characterization.
- `SpectralBaseline.lean` — disjoint-union baseline $K_{n - \delta + k - 2} \cup \overline{K_{\delta - k + 2}}$,
  quadratic-form difference formula, `lemma31`, and `lemma32`.
- `SpectralFamily.lean` — max-one Perron vector normalization, extremal selection in
  $\mathcal{A}_2(n, k, \delta)$, `lemma33`, `lemma34`, `lemma36`, and maximum attainment on
  $Z_1$ / $Y_1$.
- `SpectralUpperBound.lean` — Perron variation bound `lemma37` and strict upper bound `lemma38`.
- `MainTheorem.lean` — `dirac_isVertexConnected`, `th15`, `th15_iff`, non-vacuity witnesses, and
  the literal spanning-subgraph counterexample.
- `EdgeConnectivity.lean` — Collatz–Wielandt quotient bounds and Cioabă's edge-connectivity
  criterion (`theorem_1_1`).
- `CliqueJoinSpectral.lean` — spectral monotonicity and slack bounds for $K_s \vee (K_a \cup K_b)$.
- `IntroAdjacencyConnectivity.lean` — single-edge deletion Collatz–Wielandt bounds and `th14`.
- `HamiltonianFamilies.lean` — $M_k(n)$, $L_k(n)$, $\mathcal{M}_1(n, k)$, $\mathcal{L}_1(n, k)$,
  and Stanley's spectral edge bound.
- `HamiltonianStability.lean` — Li–Ning Bondy–Chvátal stability theorem.
- `ThreePartHelpers.lean` — shared `A ⊕ (B ⊕ C)` embedding and quadratic-sum deletion helpers.
- `IntroAdjacencyHamilton.lean` — Nikiforov's adjacency Hamiltonicity criterion (`th12`).
- `IntroSignlessHamiltonMk.lean` — signless Laplacian spectral exclusion for $M_k(n)$ deletions.
- `IntroSignlessHamiltonLk.lean` — signless Laplacian spectral exclusion for $L_k(n)$ deletions
  and Li–Liu–Peng's Theorem 1.3 (`th13`).
