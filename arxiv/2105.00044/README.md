# On $(k, l, H)$-Kernels by Walks and the $H$-Class Digraph (`arXiv:2105.00044v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On $(k,l,H)$-kernels by walks and the H-class digraph*
- **Author(s)**: Hortensia Galeana-Sánchez, Miguel Tecpa-Galván
- **Copyright**: Copyright © 2021 Hortensia Galeana-Sánchez, Miguel Tecpa-Galván (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00044 (`arXiv:2105.00044v2`); `main.tex`; arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean Namespace**: `Papers.arxiv_2105_00044`
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Scope

This formalization covers all definitions, intermediate lemmas, propositions, theorems, corollaries,
parameter-matched finite witnesses illustrating Figures 1–2 (whose external graphics `Imagen1` and
`Imagen2` are omitted from the arXiv source archive), and sharp counterexamples across Sections 1–5
of `arXiv:2105.00044v2` under standard Lean axioms. All statements are formulated on canonical
digraph, walk, path-kernel, $(k, l)$-kernel, unilateral, and strongly connected carriers from
`PaperLib.Combinatorics.Digraph.PathKernel` and `PaperLib.Combinatorics.Digraph.Unilateral`.
Following the standing convention of Section 2 ("For terminology and notation not defined here, we
refer the reader to [1]", `\cite{1}` at `main.tex:74`, Bang-Jensen & Gutin, *Digraphs: Theory,
Algorithms and Applications*, where digraphs are finite),
existence theorems that invoke Berge's path-kernel theorem or König's transitive kernel theorem
carry `[Finite V]`, while structural implication lemmas hold for arbitrary vertex types `V`.

See [Formalization Notes](#formalization-notes) for two statement discrepancies documented with explicit Lean
counterexamples and repaired theorems.

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2105_00044/Defs.lean) | Sections 1–2 | $H$-colored digraphs, obstruction-free vertices, $H$-class partitions, $H$-class digraph $C_{\mathscr{F}}(D)$, walk-preservativeness, walk obstructions, $H$-length $l_H(W)$, $(k, l, H)$-kernels by walks, monochromatic paths and alternating walks, Lemmas 2.1–2.5 |
| [`WalkObstructions.lean`](Papers/arxiv_2105_00044/WalkObstructions.lean) | Section 3 (part 1) | Lemma 3.1(a)–(d), Lemma 3.1(b) counterexample and repair, obstruction-induced walks in $C_{\mathscr{F}}(D)$, cycle extraction, restriction to non-isolated vertices |
| [`FirstResults.lean`](Papers/arxiv_2105_00044/FirstResults.lean) | Section 3 (part 2) | Lemmas 3.2–3.5, Theorem 3.6, Corollaries 3.7–3.8 |
| [`Absorbency.lean`](Papers/arxiv_2105_00044/Absorbency.lean) | Section 3 (part 3) | Proposition 3.9, parameter-matched finite witnesses for Figures 1–2 (omitted external graphics), Lemma 3.10, Proposition 3.11 |
| [`MainResults.lean`](Papers/arxiv_2105_00044/MainResults.lean) | Section 4 | Propositions 4.1, 4.2, 4.3, and 4.4 (repaired and extended to $k \geq 2$) |
| [`Consequences.lean`](Papers/arxiv_2105_00044/Consequences.lean) | Section 5 | Theorems 5.1–5.5; joint Section 5 non-vacuity witness; Proposition 4.4 counterexample |
| [`../arxiv_2105_00044.lean`](Papers/arxiv_2105_00044/) | All | Top-level module re-exporting all submodules |

## Source-to-Lean Fidelity Table

| Source Label / Item | Paper Statement | Lean Declaration | Module | Carrier & Hypotheses | Proof & Axiom Status | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Sec. 2 (line 123) | $H$-colored digraph, obstruction-free vertex, and $H$-digraph | `IsObstructionFree`, `IsHDigraph` | `Defs.lean` | `D : Digraph V`, `H : Digraph C`, `ρ : V → V → C` | Definition | Equivalent characterization in `isHDigraph_iff_forall_isObstructionFree` |
| Sec. 2 (line 125) | $H$-class partition $\mathscr{F}$ of $A(D)$ | `IsHClassPartition` | `Defs.lean` | `ℱ : Set (Set (V × V))` | Definition | Unique class membership in `IsHClassPartition.existsUnique_mem` |
| Sec. 2 (lines 125–127) | $H$-class digraph $C_{\mathscr{F}}(D)$ and class neighborhoods | `hClassDigraph`, `inClassSet`, `outClassSet`, `incClassSet`, `outClassNeighborSet` | `Defs.lean` | `Digraph ℱ` | Definition | Allows self-loops on $C_{\mathscr{F}}(D)$ |
| Sec. 2 (line 125) | Walk-preservative $H$-class partition | `IsWalkPreservative` | `Defs.lean` | `∀ {F₁ F₂ : ℱ}, (hClassDigraph D ℱ).Adj F₁ F₂ → ...` | Definition | Preserved on non-isolated induced subdigraph (`IsWalkPreservative.nonIsolated`) |
| Sec. 2 (lines 130–133) | $H$-walk, obstruction set $O_H(W)$, and $H$-length $l_H(W)$ | `walkObstructionFinset`, `IsHWalk`, `hLength` | `Defs.lean` | `ArrowWalk D.AdjHom u v`, `Finset ℕ` | Definition | Handles both open walks ($u \neq v$) and closed walks ($u = v$) |
| Sec. 2 (lines 136–138, 146–151) | $(k, H)$-independent, $(l, H)$-absorbent, $(k, l, H)$-kernel by walks, and specializations (i)–(iv) | `IsKIndepByHWalks`, `IsLAbsorbentByHWalks`, `IsKLHKernelByWalks`, `IsKHKernelByWalks`, `IsHKernelByWalks`, `IsKernelByMonochromaticPaths`, `IsKernelByAlternatingWalks`, `isKLHKernelByWalks_two_one_bot_iff`, `isKLHKernelByWalks_bot_iff`, `isHKernelByWalks_monochromatic_iff_isKernelByMonochromaticPaths`, `isHKernelByWalks_alternating_iff_isKernelByAlternatingWalks`, `isHKernelByWalks_iff_isKHKernelByWalks_two` | `Defs.lean` | `K : Set V`, `k l : ℕ` | Definition & proved equivalences; standard Lean axioms | Specializes to kernels, $(k, l)$-kernels, kernels by monochromatic paths, kernels by alternating walks, and $H$-kernels |
| Lemma 2.1, Theorem 2.2, Lemmas 2.3–2.5 | Background path-kernel, symmetric $(k, l)$-kernel, $H$-digraph, and isolated-vertex reductions | `isPathKernel_exists_inDegree_ne_zero`, `isSymmetric_exists_kKernel`, `isSymmetric_exists_klKernel`, `IsHDigraph.isKLHKernelByWalks_of_isPathKernel`, `isKLHKernelByWalks_union_isolated_of_induce` | `Defs.lean` | `Digraph V`, `Digraph C`, `ℱ` | Proved; standard Lean axioms | Connects upstream `PaperLib` path-kernel and $(k, l)$-kernel results |
| Lemma 3.1(a)–(d) | Structural properties of $C_{\mathscr{F}}(D)$, $H$-walks, and $l_H(W_1 \cup W_2)$ | `inClassSet_adj_outClassSet`, `IsObstructionFree.existsUnique_mem_arcSpanVerts`, `lemma3_1b_counterexample`, `IsHWalk.existsUnique_subset_of_length_pos`, `hLength_comp_eq_or_eq_succ` | `WalkObstructions.lean` | `Digraph V`, `ArrowWalk` | Proved; standard Lean axioms | Lemma 3.1(b) repaired with $d^-(x) \neq 0 \wedge d^+(x) \neq 0$ (see [Formalization Notes](#formalization-notes)) |
| Lemma 3.2 | Arc-induced union of independent classes in $C_{\mathscr{F}}(D)$ is an $H$-digraph | `isHDigraph_arcInduce_sUnion_of_isPairwiseIndep` | `FirstResults.lean` | `(hClassDigraph D ℱ).IsPairwiseIndep 𝒮` | Proved; standard Lean axioms | Exact correspondence |
| Lemma 3.3 | Strongly connected $D$ implies strongly connected $C_{\mathscr{F}}(D)$ | `IsStronglyConnected.hClassDigraph` | `FirstResults.lean` | `D.IsStronglyConnected` | Proved; standard Lean axioms | Exact correspondence |
| Lemma 3.4 | Distinct vertices in a path kernel of $D\langle \bigcup_{F \in \mathcal{S}} F \rangle$ lie in distinct unilateral classes | `ne_of_mem_isPathKernel_arcInduce_of_isUnilateral` | `FirstResults.lean` | `∀ F ∈ 𝒮, (D.arcInduce F.1).IsUnilateral` | Proved; standard Lean axioms | Exact correspondence |
| Lemma 3.5 | Strongly connected $D\langle F \rangle$ implies walk-preservativeness, symmetric $C_{\mathscr{F}}(D)$, and disjoint class vertex sets | `isWalkPreservative_of_forall_isStronglyConnected`, `isSymmetric_hClassDigraph_of_forall_isStronglyConnected`, `disjoint_arcSpanVerts_of_isPairwiseIndep_of_forall_isStronglyConnected` | `FirstResults.lean` | `∀ F ∈ ℱ, (D.arcInduce F).IsStronglyConnected` | Proved; standard Lean axioms | All three parts (a), (b), (c) formalized |
| Theorem 3.6, Corollaries 3.7–3.8 | Obstruction-free $H$-walk reachability implies existence of an $H$-kernel by walks, monochromatic paths, or alternating walks | `exists_isHKernelByWalks_of_forall_exists_obstructionFree_hWalk`, `exists_isKernelByMonochromaticPaths_of_forall_exists_walk`, `exists_isKernelByAlternatingWalks_of_forall_exists_walk` | `FirstResults.lean` | `[Finite V]` | Proved; standard Lean axioms | Includes direct monochromatic-path and alternating-walk corollaries |
| Proposition 3.9, Figures 1–2 (external graphics omitted from arXiv archive) | Path kernel in $D\langle \bigcup_{F \in \mathcal{S}} F \rangle$ is $(l + 1)$-$H$-absorbent by walks | `isLAbsorbentByHWalks_succ_of_isPathKernel`, `proposition3_9_tightness_witness`, `proposition3_9_not_walkPreservative_counterexample` | `Absorbency.lean` | `IsWalkPreservative D ℱ`, `IsPairwiseIndep 𝒮`, `IsLAbsorbent l 𝒮` | Proved; standard Lean axioms | Parameter-matched loopless finite witnesses ($6$ classes with $l = 3$ on `Fin 5` for Fig. 1; $5$ classes with $l = 4$ on `Fin 6` for Fig. 2) |
| Lemma 3.10, Proposition 3.11 | Existence of a path kernel $K \subseteq V(D\langle \bigcup_{G \in N^+(\mathcal{S})} G \rangle)$ | `exists_inClassSet_inter_nonempty_of_isPathKernel`, `exists_isPathKernel_subset_arcSpanVerts_outClassNeighborSet` | `Absorbency.lean` | `[Finite V]`, `IsWalkPreservative D ℱ`, `IsLoopedSinkFree` | Proved; standard Lean axioms | Uses non-loop out-neighbor availability (`IsLoopedSinkFree`) on $C_{\mathscr{F}}(D)$, which may carry self-loops |
| Proposition 4.1 | Girth $\geq k$ and $N^-_{\mathscr{F}}(x) \subseteq \mathcal{S}$ criterion for $(k, l + 1, H)$-kernels by walks | `isKLHKernelByWalks_succ_of_girth_of_subset_outClassNeighborSet`, `exists_isKLHKernelByWalks_of_girth` | `MainResults.lean` | `[Finite V]`, `IsLoopedSinkFree` | Proved; standard Lean axioms | Both the remark (line 416) and the full theorem formalized |
| Proposition 4.2 | $N^+(\mathcal{S}) = \emptyset$ criterion for $(k, l + 1, H)$-kernels by walks | `isKLHKernelByWalks_succ_of_outClassNeighborSet_eq_empty` | `MainResults.lean` | `outClassNeighborSet D ℱ 𝒮 = ∅`, `2 ≤ k` | Proved; standard Lean axioms | Exact correspondence |
| Proposition 4.3 | Unilateral sink-free classes yield $(k - 1, l + 1, H)$-kernels by walks | `isKLHKernelByWalks_pred_succ_of_forall_isUnilateral` | `MainResults.lean` | `3 ≤ k`, `IsUnilateral`, `IsSinkFree` | Proved; standard Lean axioms | Exact correspondence |
| Proposition 4.4 | Strongly connected classes with obstruction-free vertices yield $(k + 1, l + 1, H)$-kernels by walks | `exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected_of_two_le`, `exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected` | `MainResults.lean` | `IsWalkPreservative D ℱ`, `2 ≤ k` / `3 ≤ k` | Proved; standard Lean axioms | Repaired with `IsWalkPreservative` and extended to $k \geq 2$ (`proposition4_4_counterexample` in `Consequences.lean`; see [Formalization Notes](#formalization-notes)) |
| Theorem 5.1 (lines 510–515) | Finite $H$-colored digraph with $(k, l)$-kernel $\mathcal{S}$ and $N^+(\mathcal{S}) = \emptyset$ has a $(k, l + 1, H)$-kernel by walks | `exists_isKLHKernelByWalks_of_outClassNeighborSet_eq_empty` | `Consequences.lean` | `[Finite V]`, `2 ≤ k`, `1 ≤ l` | Proved; standard Lean axioms | Proves exact Theorem 5.1 statement (line 511; proof prose on line 514 writes $(k, l, H)$ for $(k, l + 1, H)$) |
| Theorem 5.2 | Strongly connected finite $H$-colored digraph girth/in-neighborhood existence theorem | `exists_isKLHKernelByWalks_of_isStronglyConnected_of_girth` | `Consequences.lean` | `[Finite V]`, `D.IsStronglyConnected` | Proved; standard Lean axioms | Exact correspondence |
| Theorem 5.3 | Finite unilateral sink-free classes existence theorem for $(k - 1, l + 1, H)$-kernels by walks | `exists_isKLHKernelByWalks_pred_succ_of_forall_isUnilateral` | `Consequences.lean` | `[Finite V]`, `3 ≤ k`, `1 ≤ l`, `IsUnilateral`, `IsSinkFree` | Proved; standard Lean axioms | Exact correspondence |
| Theorem 5.4 | Strongly connected classes yield $(k, l, H)$-kernels by walks for all $k \geq 2$ and $l \geq k + 1$ | `exists_isKLHKernelByWalks_of_forall_isStronglyConnected` | `Consequences.lean` | `[Finite V]`, `2 ≤ k`, `k + 1 ≤ l` | Proved; standard Lean axioms | Joint non-vacuity verified in `sectionFive_nonvacuity_witness` |
| Theorem 5.5 | Strongly connected classes with obstruction-free vertices yield $(k, H)$-kernels by walks for all $k \geq 2$ | `exists_isKHKernelByWalks_of_forall_isStronglyConnected_obstructionFree` | `Consequences.lean` | `[Finite V]`, `2 ≤ k` | Proved; standard Lean axioms | Joint non-vacuity verified in `sectionFive_nonvacuity_witness` |

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of
Hortensia Galeana-Sánchez and Miguel Tecpa-Galván, *On $(k,l,H)$-kernels by walks and the
$H$-class digraph*, `arXiv:2105.00044v2`.

### 1. Lemma 3.1(b) (Section 3, lines 165, 170)

- **Source statement (`arXiv:2105.00044v2`)**: Lemma 3.1(b) states that if $x \in V(D)$ is
  obstruction-free in $(D, \rho)$ and $d(x) \neq 0$, then there exists a unique class
  $F \in \mathscr{F}$ such that $x \in V(D\langle F \rangle)$.
- **Discrepancy**: When $x$ is a source ($d^-(x) = 0$ and $d^+(x) \geq 2$) or a sink
  ($d^+(x) = 0$ and $d^-(x) \geq 2$), there is no $2$-walk centered at $x$, so $x$ is vacuously
  obstruction-free even when its incident arcs lie in distinct $H$-classes.
- **Lean counterexample**:
  [`Papers.arxiv_2105_00044.lemma3_1b_counterexample`](Papers/arxiv_2105_00044/WalkObstructions.lean) constructs the
  loopless $3$-vertex digraph $D$ on `Fin 3` with arcs $(0, 1)$ and $(0, 2)$, color digraph
  $H = \bot$ on `Fin 2`, coloring $\rho(0, 1) = 0$, $\rho(0, 2) = 1$, and $H$-class partition
  $\mathscr{F} = \{\{(0, 1)\}, \{(0, 2)\}\}$. Vertex $0$ is obstruction-free and non-isolated
  ($d(0) = 2$), yet $0 \in V(D\langle F_1 \rangle) \cap V(D\langle F_2 \rangle)$ for $F_1 \neq F_2$.
- **Repaired formalization**:
  [`Papers.arxiv_2105_00044.IsObstructionFree.existsUnique_mem_arcSpanVerts`](Papers/arxiv_2105_00044/WalkObstructions.lean)
  proves uniqueness of $F \in \mathscr{F}$ with $x \in V(D\langle F \rangle)$ under the sharp
  hypothesis that $x$ is obstruction-free and satisfies both $d^-(x) \neq 0$ and $d^+(x) \neq 0$
  (the exact condition used in subsequent applications such as Proposition 4.4, where
  $D\langle F \rangle$ is strongly connected).

### 2. Proposition 4.4 (Section 4, lines 473–476; proof line 488)

- **Source statement (`arXiv:2105.00044v2`)**: Proposition 4.4 (lines 473–476) omits the hypothesis
  that $\mathscr{F}$ is walk-preservative, whereas its proof on line 488 invokes Lemma 3.5(a)
  (which assumes every $F \in \mathscr{F}$ is strongly connected,
  not merely $F \in \mathcal{S}$) together with Proposition 3.9 (line 274), which
  requires walk-preservativeness (shown necessary in Figure 2,
  [`Papers.arxiv_2105_00044.proposition3_9_not_walkPreservative_counterexample`](Papers/arxiv_2105_00044/Absorbency.lean)).
- **Discrepancy**: Without `IsWalkPreservative D ℱ`, a $(k, l)$-kernel $\mathcal{S}$ of
  $C_{\mathscr{F}}(D)$ whose classes induce strongly connected subdigraphs with obstruction-free
  vertices need not yield a $(k + 1, l + 1, H)$-kernel by walks in $D$, because $(l + 1)$-$H$-absorbency
  by walks can fail.
- **Lean counterexample**:
  [`Papers.arxiv_2105_00044.proposition4_4_counterexample`](Papers/arxiv_2105_00044/Consequences.lean) exhibits a
  loopless $9$-vertex digraph $D$ on `Fin 9` without isolated vertices, with $H$-class partition
  $\mathscr{F} = \{F_1, F_2, F_3\}$ ($H = \mathrm{ofArcSet}\{(0, 0)\}$ on `Fin 4`) where
  $\mathcal{S} = \{F_1\}$ is a $(3, 1)$-kernel of $C_{\mathscr{F}}(D)$, $D\langle F_1 \rangle$ is
  strongly connected with obstruction-free vertex $0 \in V(D\langle F_1 \rangle)$, $\mathscr{F}$ is
  not walk-preservative, and $D$ admits no $(4, 2, H)$-kernel by walks because of the
  vertex-disjoint alternating $4$-cycle $5 \to 6 \to 7 \to 8 \to 5$.
- **Repaired formalization**:
  [`Papers.arxiv_2105_00044.exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected`](Papers/arxiv_2105_00044/MainResults.lean)
  and
  [`Papers.arxiv_2105_00044.exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected_of_two_le`](Papers/arxiv_2105_00044/MainResults.lean)
  establish the conclusion (for $k \geq 3$ and extended to $k \geq 2$) under `IsWalkPreservative D ℱ`.
  In Theorem 5.5, all classes $F \in \mathscr{F}$ induce strongly connected
  subdigraphs, so walk-preservativeness holds automatically by Lemma 3.5(a).
