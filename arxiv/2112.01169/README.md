# Formalization of `arXiv:2112.01169`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Li Dai, *Minimum leader selection for Structural Controllability of
Undirected Graphs with Leader-follower Framework* (`main.tex`,
`arXiv:2112.01169`).

## Formalization Notes

This document records the compiled statement discrepancies identified during formalization of
Li Dai, *Minimum leader selection for Structural Controllability of Undirected Graphs with
Leader-follower Framework* (`main.tex`, `arXiv:2112.01169`).
Each entry is backed by a compiling counterexample or disproof theorem in `Papers.arxiv_2112_01169`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a sharp
amended statement used for all downstream proofs.

### 1. Simplification-Graph Critical-Set Equivalence (`§3.1`, `main.tex:315-316`)

- **Source statement**: For a proper subset $S \subset V(G)$ of a connected graph $G$, `main.tex:315-316`
  states that $S$ is a critical set (CS) of $G$ if and only if $S$ is a CS of $\tilde{G}$, and
  further shifts eigenvalues by $\lambda - 1$ for case ① vertices ($N_S(v) = S$).
- **Note**: Deleting outside vertices $v \in \overline{S}$ with $N_S(v) = S$ can disconnect
  $\tilde{G}$ and create an isolated component in $\tilde{G}$ supporting a spurious eigenvector,
  so $S$ can be a CS of $\tilde{G}$ without being a CS of $G$. (Additionally, when $m$ vertices in
  $\overline{S}$ satisfy $N_S(v) = S$, the Laplacian eigenvalue on $S$ shifts by $m$ rather than
  only $1$.)
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_01169.not_isCriticalSet_simplifiedGraph_iff_unamended`
  (`Papers/arxiv_2112_01169/TreeNecessities.lean`), instantiated on the 4-vertex path $P_4$
  (`0-1-2-3`) with $S = \{1, 3\}$: vertex $2 \in \overline{S}$ satisfies $N_S(2) = S$ and is
  removed, isolating $3$ in $\tilde{G}$ so $S$ is a CS of $\tilde{G}$ even though $S$ is not a CS
  of $P_4$.
- **Formalization**: `Papers.arxiv_2112_01169.isCriticalSet_simplifiedGraph_iff`
  (`Papers/arxiv_2112_01169/TreeNecessities.lean`), which adds $|S| \ge 2$ and the condition that
  either no $w \notin S$ has $N_S(w) = S$ or $\tilde{G}$ is connected. All downstream results hold
  on the repaired equivalence.

### 2. Isolated Vertices in $G[S]$ (Proposition 7, `main.tex:603-605`)

- **Source statement**: Claims that if $S$ is a critical set (CS) of a tree $G$ and there exists
  $v_0 \in S$ with $d_{\tilde{G}[S]}(v_0) = 0$ and $d_{\tilde{G}}(v_0) = t$, then the inducing
  eigenvalue is $\lambda = t$ and $d_{\tilde{G}}(v) = t$ for all $v \in S$ with
  $d_{\tilde{G}[S]}(v) = 0$.
- **Note**: Merely assuming $S$ is a CS allows the inducing eigenvector $\mathbf{y}$ to
  vanish at $v_0 \in S$, falsifying both $\lambda = d_{\tilde{G}}(v_0)$ and equality of
  $\tilde{G}$-degrees across isolated vertices of $G[S]$. Even when $S$ is a perfect critical set
  (PCS), vertices $w \notin S$ with $N_S(w) = S$ shift the eigenvalue by
  $|\{w \notin S \mid N_S(w) = S\}|$. (Note that the paper's own application in
  Proposition 8 at `main.tex:612` relies on $S$ being an MPCS so
  $y_v \neq 0$ on $S$.)
- **Counterexample and disproof**:
  `Papers.arxiv_2112_01169.propositionOfIsolatedVertexInGS_counterexample` and
  `Papers.arxiv_2112_01169.not_propositionOfIsolatedVertexInGS_unamended`
  (`Papers/arxiv_2112_01169/TreeCharacterization.lean`), constructed on the 6-vertex tree with
  edges `0-1, 0-2, 0-3, 3-4, 4-5`, $S = \{1, 2, 4\}$, and Laplacian eigenvector
  $\mathbf{y} = (0, 1, -1, 0, 0, 0)$ with eigenvalue $\mu = 1$: vertex $4 \in S$ is isolated in
  $G[S]$ with $d_{\tilde{G}}(4) = 2 \neq \mu$, while vertex $1 \in S$ is also isolated in $G[S]$
  with $d_{\tilde{G}}(1) = 1 \neq 2$.
- **Adjusted formulations**:
  - `Papers.arxiv_2112_01169.eigenvalue_and_degree_of_isolated_in_sub`
    (`Papers/arxiv_2112_01169/TreeCharacterization.lean`): assumes $S$ is a PCS ($y_v \neq 0$ for
    all $v \in S$), giving $\mu = d_{\tilde{G}}(v_0) + |\{w \notin S \mid N_S(w) = S\}|$ and equal
    $\tilde{G}$-degrees across isolated vertices of $G[S]$.
  - `Papers.arxiv_2112_01169.eigenvalue_eq_degree_of_isolated_of_neighborsIn_ne` and
    `Papers.arxiv_2112_01169.eigenvalue_eq_degree_of_isMinimalPerfectCriticalSet_of_isolated`
    (`Papers/arxiv_2112_01169/TreeCharacterization.lean`): shift-free form $\mu = d_{\tilde{G}}(v_0)$
    when no $w \notin S$ satisfies $N_S(w) = S$, or when $S$ is an MPCS with $|S| \ge 3$.

### 3. Characterization of Special Tree MPCS (Theorem 5, `main.tex:682-685`)

- **Source statement**: Claims that if $G$ is a tree, $S \subset V(G)$ contains $v_0 \in S$ with
  $d_{\tilde{G}[S]}(v_0) = 0$, and $|N_{\tilde{G}}(v) \cap \overline{S}| \le 1$ for all $v \in S$,
  then $S$ is an MPCS if and only if $|N_{\tilde{G}}(v) \cap \overline{S}| = 1$ for all $v \in S$.
- **Note**: Both directions require additional hypotheses invoked in the proof:
  1. **Forward direction ($\Rightarrow$)**: Fails for $|S| = 2$ on the 3-vertex path $P_3$
     (`0-1-2`) with $S = \{0, 2\}$. Here $S$ is an MPCS, $0$ is isolated in $G[S]$, and vertex $1$
     has $N_S(1) = S$ and is removed in $\tilde{G}$, so $\overline{S}$ in $\tilde{G}$ is empty
     and $|N_{\tilde{G}}(v) \cap \overline{S}| = 0 \neq 1$.
  2. **Backward direction ($\Leftarrow$)**: Fails on $P_4$ (`0-1-2-3`) with $S = \{0, 3\}$, where
     $|N_{\tilde{G}}(v) \cap \overline{S}| = 1$ holds and $\tilde{G}$ is connected, because
     $\tilde{G}[\overline{S}]$ contains edge `1-2` and $|N_S(1)| = 1$ (the proof at
     `main.tex:730` invokes Proposition 5 and
     Proposition 6, which hold for MPCSs). Moreover, even when adding
     $|S| \ge 3$, $\tilde{G}[\overline{S}]$ edgeless, and $d_{\tilde{G}}(w) = 2$ for all
     $w \in \overline{S}$, the backward implication still fails if $\tilde{G}$ is disconnected: on
     the 7-vertex tree `4-0, 4-1, 5-2, 5-3, 4-6, 6-5` with $S = \{0, 1, 2, 3\}$, deleting vertex $6$
     disconnects $\tilde{G}$ and the proper subset $\{0, 1\} \subset S$ is already a PCS.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_01169.theoremCharacterizationOfS_mp_unamended_false` and
  `Papers.arxiv_2112_01169.theoremCharacterizationOfS_mpr_unamended_false`
  (`Papers/arxiv_2112_01169/TreeCharacterization.lean`).
- **Adjusted formulations**:
  - `Papers.arxiv_2112_01169.isMinimalPerfectCriticalSet_iff_of_isolated_and_compl_neighbor_le_one`
    (`Papers/arxiv_2112_01169/TreeCharacterization.lean`): includes $|S| \ge 3$ and adds on the
    right-hand side that $\tilde{G}$ is connected, $\tilde{G}[\overline{S}]$ is edgeless, and every
    $w \in V(\tilde{G}) \setminus S$ has $d_{\tilde{G}}(w) = 2$.
  - `Papers.arxiv_2112_01169.isMinimalPerfectCriticalSet_iff_of_isolated_of_neighborsIn_ne`
    (`Papers/arxiv_2112_01169/TreeCharacterization.lean`): alternative form replacing $|S| \ge 3$
    with $\forall w \notin S,\, N_S(w) \neq S$. Both variants suffice for the synthetic tree (§4.1)
    and Cayley tree (§4.3) analyses.

### 4. Cayley Tree Values and Asymptotics (`Table 2`, `main.tex:1428, 1432-1440`)

- **$g = 5$ ratio $N_1(C(5))$ (`main.tex:1428`)**: Table 2 lists $n = 94$, $n_l = 26$, and
  $N_1 = \frac{23}{47}$, whereas $\frac{n_l}{n} = \frac{26}{94} = \frac{13}{47}$.
  - *Disproof*: `Papers.arxiv_2112_01169.not_cayley_g5_N1_eq_23_47`
    (`Papers/arxiv_2112_01169/CayleyTreeTable.lean`).
  - *Repair*: `Papers.arxiv_2112_01169.cayley_g5_N1_eq`
    (`Papers/arxiv_2112_01169/CayleyTreeTable.lean`).
- **Closed-form $n_l(g)$ and asymptotic $N_1(C(g))$ for $g \ge 6$ (`main.tex:1432-1440`)**:
  Table 2 reports $n_l(g) = \frac{51}{64}\cdot 2^g$ with $N_1 \to \frac{17}{64}$ for
  $g \not\equiv 5 \pmod 4$, and $n_l(g) = \frac{27}{32}\cdot 2^g$ with $N_1 \to \frac{9}{32}$ for
  $g \equiv 5 \pmod 4$. Those coefficients correspond only to $g = 6$ ($n_l(6) = 51 =
  \frac{51}{64}\cdot 64$) and $g = 5$ (at $g = 5$, $\frac{27}{32}\cdot 32 = 27 \neq 26$; at
  $g = 9$, $n_l(9) = 410 \neq 432$; at $g = 10$, $n_l(10) = 819 \neq 816$). The exact period-4
  recurrence yields $5\, n_l(g) = 2^{g+2} + 2$ when $g \equiv 1 \pmod 4$ and
  $5\, n_l(g) + 2^{(g+2) \bmod 4} = 2^{g+2}$ when $g \not\equiv 1 \pmod 4$, so
  $N_1(C(g)) = \frac{n_l(g)}{3\cdot 2^g - 2} \to \frac{4}{15}$ as $g \to \infty$.
  - *Disproofs*: `Papers.arxiv_2112_01169.not_cayley_nl_eq_51_div_64`,
    `Papers.arxiv_2112_01169.not_cayley_nl_eq_27_div_32`,
    `Papers.arxiv_2112_01169.not_cayley_indexN1_tendsto_17_64`, and
    `Papers.arxiv_2112_01169.not_cayley_indexN1_tendsto_9_32`
    (`Papers/arxiv_2112_01169/CayleyTreeTable.lean`).
  - *Repairs*: `Papers.arxiv_2112_01169.cayleyMinLeaders_closed_form_mod1`,
    `Papers.arxiv_2112_01169.cayleyMinLeaders_closed_form_ne_mod1`,
    `Papers.arxiv_2112_01169.min_leader_count_cayleyTree`
    (`Papers/arxiv_2112_01169/CayleyTree.lean`), and
    `Papers.arxiv_2112_01169.cayley_indexN1_tendsto`
    (`Papers/arxiv_2112_01169/CayleyTreeTable.lean`).
- **$g = 5$ index $N_2(C(5))$ (`main.tex:1428`)**: Table 2 reports
  $N_2(C(5)) = 2.2685 \times 10^{-14}$ (matching $3 \cdot 7^2 \cdot 2^{24} / \binom{94}{26}$),
  whereas each of the two arms carrying an extra leader can also select both vertices of any of
  its $8$ twin-pendant pairs rather than picking an ancestor at depth $\le 2$ (yielding
  $7 + 8/2 = 11$ choices per extra-leader arm, or $n_s(5) \ge 3 \cdot 121 \cdot 2^{24}$ and
  $N_2(C(5)) > 5 \times 10^{-14}$).
  - *Disproof*: `Papers.arxiv_2112_01169.not_cayley_g5_N2_eq`
    (`Papers/arxiv_2112_01169/CayleyTreeTable.lean`).
  - *Repair*: `Papers.arxiv_2112_01169.cayley_g5_minLeaderSets_card_ge`
    (`Papers/arxiv_2112_01169/CayleyTreeTable.lean`).

## Source & Attribution

- **Title**: *Minimum leader selection for Structural Controllability of Undirected Graphs with Leader-follower Framework*
- **Author(s)**: Li Dai
- **Copyright**: Copyright © 2021 Li Dai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01169 (`arXiv:2112.01169v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, theorems, benchmark graphs, counterexamples, and repaired
  statements from Sections 1–4 of `main.tex` are formalized inside
  `namespace Papers.arxiv_2112_01169` and exported by `Papers/arxiv_2112_01169.lean` (Section 5
  is narrative conclusion prose summarizing Sections 2–4).
- Every declaration is proved under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s.
- Minor source discrepancies identified during formalization are resolved via explicit
  standard-Lean-axioms disproofs and sharp amended theorems, on which all downstream proofs rest;
  see [Formalization Notes](#formalization-notes) for the complete inventory (Section 3.1 simplification-graph
  equivalence, Proposition 7, Theorem 5,
  and Table 2). Consistent with Section 2 (`main.tex:163`), theorems
  requiring nontrivial graphs state `2 ≤ Fintype.card V` explicitly, and
  Definition 2 retains the critical-set support condition `y_{\overline{S}} = 0` from
  its opening sentence.

## Module Structure

- `Papers/arxiv_2112_01169.lean`: Root export module re-exporting all nine leaf modules.
- `Papers/arxiv_2112_01169/Defs.lean`: Leader-follower dynamics (`followerStateMatrix`,
  `followerInputMatrix`, `IsLeaderControllable`), Kalman rank equivalence, Laplacian eigenvectors,
  critical / perfect critical / minimal perfect critical sets (CS / PCS / MPCS), minimum leader
  sets (`IsMinimumLeaderSet`), and the simplification graph `simplifiedGraph G S` ($\tilde{G}$).
- `Papers/arxiv_2112_01169/CriticalSets.lean`: Sections 1.2 and 2 (Proposition 1,
  Remark 1, Equation (1), Equation (2),
  Proposition 2, Lemma 1, Theorem 1, Theorem 2), plus
  explicit verification of Figures 1 and 3 (`fig1Graph`, `fig3GraphA`, `fig3GraphB`).
- `Papers/arxiv_2112_01169/TreeNecessities.lean`: Sections 3.1–3.3 ($\tilde{G}$ transfer with
  `not_isCriticalSet_simplifiedGraph_iff_unamended` / `isCriticalSet_simplifiedGraph_iff`,
  Proposition 3, Theorem 3,
  Proposition 4, Proposition 5,
  Proposition 6, Theorem 4, and the
  isolated-set MPCS equivalence).
- `Papers/arxiv_2112_01169/TreeCharacterization.lean`: Section 3.4
  (Proposition 7 disproof + adjusted formulations,
  Proposition 8, Lemma 2, and
  Theorem 5 disproofs + adjusted formulations).
- `Papers/arxiv_2112_01169/NetworkConstructions.lean`: Explicit graph constructions and structural
  theorems for the 15-vertex synthetic tree (`syntheticTree`, Fig. 6), the deterministic
  scale-free network `D(g)` (`dsfnGraph g`, Fig. 7), and the Cayley tree `C(g)` (`cayleyTree g`,
  Fig. 8).
- `Papers/arxiv_2112_01169/SyntheticTree.lean`: Section 4.1 (Fig. 6 and Table 1): full
  classification of the 3 MPCSs and exact enumeration of all 15 minimum leader sets of size 2.
- `Papers/arxiv_2112_01169/DSFN.lean`: Section 4.2 (Fig. 7 and Equation (9)): exact
  classification of all `3^{g-1}` twin-pair MPCSs of `D(g)`, minimum leader count `n_l = 3^{g-1}`,
  minimum leader set count `n_s = 2^{3^{g-1}}`, `N₁ = 1/3`, and `N₂ ≤ (2/3)^{3^{g-1}} → 0`.
- `Papers/arxiv_2112_01169/CayleyTree.lean`: Section 4.3 (Fig. 8 and Fig. 9): vertex count
  `3 · 2^g - 2`, twin-pendant MPCSs, the Figure 9 30-vertex non-twin MPCS for `g ≥ 5`, exact
  minimum leader counts `n_l(g)` for all `g ≥ 1` (`min_leader_count_cayleyTree`), and
  small-generation controllability criteria.
- `Papers/arxiv_2112_01169/CayleyTreeTable.lean`: Section 4.3 (Table 2): exact minimum-leader
  classifications and `N₁`, `N₂` entries for `g = 2, 3, 4`, asymptotic limits `N₁ → 4/15` and
  `N₂ → 0`, and Lean 4 counterexamples and amended statements for inaccurate `g = 5` and `g ≥ 6` Table 2 entries.
- `## Formalization Notes`: Detailed statement-discrepancy documentation.
