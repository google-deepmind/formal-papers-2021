# On the foundations and extremal structure of the holographic entropy cone (`arXiv:2102.07535v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Five minor discrepancies and two side-condition clarifications in the compiled source `arxiv4.tex` (`arXiv:2102.07535v4`) were identified and addressed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without affecting any downstream results:

1. **Proposition 2(b) (Section 2.2, `arxiv4.tex:829–830`)**: requires `C_in.linearSpan = C.linearSpan` (`prop_H_counterexample_without_equal_span`, `isFacetOf_of_le_of_linearSpan_eq`).
2. **Proposition 2(c) (Section 2.2, `arxiv4.tex`)**: requires the outer cone $Ax \ge 0$ (`C_out`) to be salient/pointed (`eq_of_extremalRayGen_subset_rays_iff`, `extremalRays_eq_of_irredundant_iff`).
3. **Trivial extreme rays of $P_{N,n}$ (Section 3.1, `arxiv4.tex:960–961`)**: `(0, 1_e)` is extreme iff at least one endpoint of $e$ is a bulk vertex (`not_isExtremalRayGen_trivialEdgeRay_of_extTerm`, `isExtremalRayGen_trivialEdgeRay_iff`).
4. **Theorem 3 (Section 3.1, `arxiv4.tex`)**: vertex existence holds unconditionally (`exists_vertex_slicePolyhedron`), while the realizing-vertex conclusion (`IsValidPair`) requires tightening $\bar{S} \in H_{N,n}$ to `IsRealizableIn` (`exists_vertex_slicePolyhedron_realizing`).
5. **Proposition 4 (Section 3.2, `arxiv4.tex:1181–1188`)**: requires $w \ne 0$ to exclude trivial rays `(-e_I, 0)` (`prop_raylift_counterexample_trivialNegSRay`, `isExtremalRayGen_zeroLiftPair`).
6. **Lemma 4 (Section 4.2, `arxiv4.tex:1700–1729`)**: applies to non-empty $I \subseteq [n]$ with $1 \le |I| \le 2$, since MMI is superbalanced yet has $\tilde{q}_\varnothing = -1 \ne 0$ (`qTilde_mmi_empty_ne_zero`, `isSuperbalanced_iff_qTilde_eq_zero`).
7. **Proposition 9 (Section 5, `arxiv4.tex:1795–1824`)**: eq. (5.3) writes $2^{N-|I|-1}-1$ instead of $2^{N-n-1}-1$, making $\mathrm{ILP}_{N,n}$ infeasible for $N > n \ge 3$ and for $n = 2, N \ge 4$ (`prop_ilp_literal_counterexample`, `isValidPair_and_le_one_iff_repairedILPFeasible`).

All items below concern compiled claims in David Avis and Sergio Hernández-Cuenca, *On the foundations and extremal structure of the holographic entropy cone*, `arXiv:2102.07535v4` (`arxiv4.tex`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2102_07535`.

---

### 1. Proposition 2(b) (Section 2.2, `arxiv4.tex:829–830`)

- **Compiled statement**: "A facet of $\mathrm{conv}\{E\}$ is a facet of $C$ if it is valid for $C$."
- **Issue**: Without assuming that the inner cone $\mathrm{conv}\{E\}$ has the same linear span as $C$ (in particular, full dimension when $C$ is full-dimensional), a facet of $\mathrm{conv}\{E\}$ has dimension $\dim(\mathrm{conv}\{E\}) - 1$, which is strictly smaller than $\dim(C) - 1$ whenever $\mathrm{span}(\mathrm{conv}\{E\}) \subsetneq \mathrm{span}(C)$. For example, in $\mathbb{R}^3$, let $C = \mathbb{R}_{\ge 0}^3$, $C_{\mathrm{in}} = \mathrm{cone}\{e_0, e_1\}$, and $\varphi(x) = x_0 + x_2$. Then $C_{\mathrm{in}} \subseteq C$, $\varphi$ is valid on $C$, and $C_{\mathrm{in}} \cap \ker\varphi = \mathbb{R}_{\ge 0} e_1$ is a $1$-dimensional facet of the $2$-dimensional cone $C_{\mathrm{in}}$, yet $C \cap \ker\varphi = \mathbb{R}_{\ge 0} e_1$ is only a $1$-dimensional ray and therefore not a $2$-dimensional facet of $C$.
- **Formal counterexample**: `Papers.arxiv_2102_07535.prop_H_counterexample_without_equal_span` (`Polyhedrality.lean`).
- **Formalization**: Assuming `C_in.linearSpan = C.linearSpan`, every facet of `C_in` supported by a functional valid on `C` is a facet of `C` (`Papers.arxiv_2102_07535.isFacetOf_of_le_of_linearSpan_eq` in `Polyhedrality.lean`). This hypothesis holds automatically in the paper's applications to $H_n$ once $E$ contains $2^n - 1$ linearly independent vectors (e.g., the star-graph rays of Proposition 1).

---

### 2. Proposition 2(c) (Section 2.2, `arxiv4.tex`)

- **Compiled statement**: "$E$ is precisely the set of extreme rays of $Ax \ge 0$ if and only if they respectively constitute $V$- and $H$-representations of $C$."
- **Clarification**: In the forward direction, identifying $C$ with the outer approximation $C_{\mathrm{out}} = \{x : Ax \ge 0\}$ from the fact that $E$ is the set of extreme rays of $C_{\mathrm{out}}$ requires $C_{\mathrm{out}}$ to be pointed (salient), i.e., to contain no lines; otherwise $C_{\mathrm{out}}$ is not the conic hull of its extreme rays.
- **Formalization**: Both `Papers.arxiv_2102_07535.eq_of_extremalRayGen_subset_rays_iff` and `Papers.arxiv_2102_07535.extremalRays_eq_of_irredundant_iff` (`Polyhedrality.lean`) include the `Salient` (pointedness) hypothesis on `C_out`. This holds in all applications to $H_n$ once the outer approximation implies nonnegativity (e.g., via subadditivity).

---

### 3. Trivial Extreme Rays of $P_{N,n}$ (Section 3.1, `arxiv4.tex:960–961`)

- **Compiled statement**: "It is easy to see that $P_{N,n}$ contains $M_{N,n}$ *trivial* extreme rays. These are formed by setting either one $S_I = -1$ or one $w(e) = 1$, and all other variables zero."
- **Issue**: When $e = \{u, v\}$ connects two distinct extended terminals $u, v \in [n; N] = [n] \cup \{N\}$, the vector $(0, \mathbf{1}_e) \in P_{N,n}$ is **not** an extreme ray of $P_{N,n}$. Indeed, setting $S_I = 1$ whenever $I$ separates $u$ and $v$ (and $S_I = 0$ otherwise) yields a nonzero vector $S$ with both $(S, \mathbf{1}_e) \in P_{N,n}$ and $(-S, 0) \in P_{N,n}$, giving a nontrivial decomposition $(0, \mathbf{1}_e) = (S, \mathbf{1}_e) + (-S, 0)$ into non-collinear elements of $P_{N,n}$. Consequently, $P_{N,n}$ has $M_{N,n} - \binom{n+1}{2}$ trivial extreme rays rather than $M_{N,n}$: all $2^n - 1$ rays $(-e_I, 0)$ together with the $\binom{N}{2} - \binom{n+1}{2}$ rays $(0, \mathbf{1}_e)$ where $e$ is incident to at least one bulk vertex.
- **Formal counterexamples**: `Papers.arxiv_2102_07535.not_isExtremalRayGen_trivialEdgeRay_of_extTerm` and `Papers.arxiv_2102_07535.not_isExtremalRayGen_trivialEdgeRay_extTerm` (`ExtremeRays.lean`).
- **Formalization**: `Papers.arxiv_2102_07535.isExtremalRayGen_trivialEdgeRay_iff` (`ExtremeRays.lean`) characterizes exactly when `(0, 1_e)` is an extreme ray of $P_{N,n}$: iff at least one endpoint of $e$ is a bulk vertex. All downstream results (Theorem 2, Corollary 3, Theorem 3, Propositions 3–5) are unaffected because they concern non-trivial extreme rays (which have $S \ne 0$ and $w \ne 0$).

---

### 4. Theorem 3 (Section 3.1, `arxiv4.tex`)

- **Compiled statement**: "If $\bar{S} \in H_{N,n}$, then there is a weight vector $\bar{w}$ such that $(\bar{S}, \bar{w})$ is a vertex of the polyhedron $Q$ defined as the intersection of $P_{N,n}$ and the hyperplanes $S = \bar{S}$."
- **Clarification**: As a literal statement about the existence of *some* vertex $(\bar{S}, w)$ of $Q$, the theorem holds unconditionally for every $\bar{S} \in \mathbb{R}^{2^n-1}$ (`Papers.arxiv_2102_07535.exists_vertex_slicePolyhedron` in `ExtremeRays.lean`). However, the proof and intended application conclude that the vertex $(\bar{S}, \bar{w})$ *realizes* $\bar{S}$ (i.e., `IsValidPair h Sbar wbar`), which begins by choosing a realizing weight $\bar{w}$ in $K_N$. Because $H_{N,n} = \mathrm{conv}\{S : S \text{ is realizable in } K_N\}$ is in general strictly larger than the set of $S$-vectors directly realizable in $K_N$ (as noted in Section 2.1 and Appendix C), the realizing-vertex conclusion requires tightening $\bar{S} \in H_{N,n}$ to `IsRealizableIn h Sbar`.
- **Formalization**: `ExtremeRays.lean` provides both the unconditional literal vertex-existence theorem `Papers.arxiv_2102_07535.exists_vertex_slicePolyhedron` and the intended realizing-vertex theorem `Papers.arxiv_2102_07535.exists_vertex_slicePolyhedron_realizing` under `IsRealizableIn h Sbar`.

---

### 5. Proposition 4 (Section 3.2, `arxiv4.tex:1181–1188`)

- **Compiled statement**: "If $(S, w)$ is an extreme ray of $P_{N,n}$, then its zero-lift $(S', w')$ is an extreme ray of $P_{N+1,n+1}$."
- **Issue**: The statement fails for the trivial extreme rays $(-e_I, 0)$ of $P_{N,n}$. Under the zero-lift $S'$, the single negative coordinate $S_I = -1$ is duplicated to **two** negative coordinates $S'_{I} = -1$ and $S'_{I \cup \{n+1\}} = -1$, while $w' = 0$. Therefore $(S', 0) = (-e_I, 0) + (-e_{I \cup \{n+1\}}, 0)$ is a sum of two non-collinear elements of $P_{N+1,n+1}$ and is not an extreme ray. In the first step of the paper's proof, one chooses for each $\varnothing \ne I \subseteq [n]$ a tight inequality $S_I = \|C(W)\|$ from (3.1a); when $w = 0$ and $S_I = -1 < 0 = \|C(W)\|$, no such tight inequality exists.
- **Formal counterexample**: `Papers.arxiv_2102_07535.prop_raylift_counterexample_trivialNegSRay` (`ExtremeRays.lean`).
- **Formalization**: Adding the hypothesis `w ≠ 0` (which holds for every non-trivial extreme ray as well as every edge-type trivial extreme ray) ensures that every coordinate $I$ attains a tight cut inequality and that the zero-lift `(S', w')` is an extreme ray of $P_{N+1,n+1}$ (`Papers.arxiv_2102_07535.isExtremalRayGen_zeroLiftPair` in `ExtremeRays.lean`). Downstream Proposition 5 (`isExtremalRayGen_zeroLiftSVec`) is unaffected because it applies to extreme rays of $H_n$ (which lift to non-trivial extreme rays of $P_{N,n}$ with $w \ne 0$).

---

### 6. Lemma 4 (Section 4.2, `arxiv4.tex:1700–1729`)

- **Compiled statement**: "An inequality $qS \ge 0$ in $\mathbb{R}^{2^n-1}$ is superbalanced if and only if $\tilde{q}_I = 0$ for every $I \subseteq [n]$ with $|I| \le 2$."
- **Issue**: Taken literally, "$I \subseteq [n]$ with $|I| \le 2$" includes the empty set $I = \varnothing$, where $\tilde{q}_\varnothing = \sum_{\varnothing \ne J \subseteq [n]} q_J$. However, superbalanced inequalities need not satisfy $\tilde{q}_\varnothing = 0$: for $n = 3$, monogamy of mutual information (MMI), $S_{12} + S_{13} + S_{23} - S_1 - S_2 - S_3 - S_{123} \ge 0$, is superbalanced (`mmi_isSuperbalanced`) yet has $\tilde{q}_\varnothing = 3 - 4 = -1 \ne 0$. The proof of Lemma 4 in `arxiv4.tex` itself concludes $\tilde{q}_{\{i\}} = \tilde{q}_{\{i,j\}} = 0$ for all $i, j \in [n]$, i.e., for all non-empty $I \subseteq [n]$ with $1 \le |I| \le 2$.
- **Formal counterexample**: `Papers.arxiv_2102_07535.mmi_isSuperbalanced` together with `Papers.arxiv_2102_07535.qTilde_mmi_empty_ne_zero` (`FacetLifting.lean`).
- **Formalization**: Quantifying over non-empty $I \in \mathrm{TermSet}\,n$ with $|I| \le 2$ (equivalently $1 \le |I| \le 2$) gives the exact equivalence `Papers.arxiv_2102_07535.isSuperbalanced_iff_qTilde_eq_zero` (`FacetLifting.lean`), which suffices for Theorem 5.

---

### 7. Proposition 9 (Section 5, `arxiv4.tex:1795–1824`)

- **Compiled statement**: Constraint (5.3) of $\mathrm{ILP}_{N,n}$ requires
  $$\sum_{W \cap [n] = I} y_{W,I} = 2^{N - |I| - 1} - 1, \qquad y_{W,I} \in \{0, 1\},$$
  and Proposition 9 states that $(S, w)$ is a valid pair in $K_N$ with $0 \le w(e) \le 1$ if and only if there exist binary assignments $y$ making $(S, w, y)$ feasible for $\mathrm{ILP}_{N,n}$.
- **Issue**: For each non-empty $I \subseteq [n]$, a subset $W \subseteq [N - 1]$ satisfies $W \cap [n] = I$ if and only if $W = I \cup B$ for some subset $B \subseteq [N - 1] \setminus [n]$. There are exactly $2^{N - n - 1}$ such subsets $W$ (independent of $|I|$). Since each $y_{W,I} \in \{0, 1\}$, the left-hand side of (5.3) is at most $2^{N - n - 1}$. Whenever $n \ge 3$ and $N > n$, choosing $|I| = 1$ gives $2^{N - 2} - 1 > 2^{N - n - 1}$ (and similarly for $n = 2, N \ge 4$ with $|I| = 1$, $2^{N - 2} - 1 > 2^{N - 3}$), so no binary assignment $y$ can satisfy (5.3) and $\mathrm{ILP}_{N,n}$ has no feasible solutions at all—even for valid pairs such as $(0, 0)$.
- **Formal counterexamples**: `Papers.arxiv_2102_07535.not_literalILPFeasible_of_three_le`, `Papers.arxiv_2102_07535.not_literalILPFeasible_of_two_eq`, `Papers.arxiv_2102_07535.prop_ilp_literal_counterexample`, and `Papers.arxiv_2102_07535.not_prop_ilp_literal` (`ILP.lean`).
- **Formalization**: Replacing $2^{N - |I| - 1} - 1$ with $2^{N - n - 1} - 1$ in constraint (5.3) enforces that at least one (and by exact count, all but one) of the $2^{N - n - 1}$ valid cuts for $I$ has $y_{W,I} = 0$, restoring the exact equivalence `Papers.arxiv_2102_07535.isValidPair_and_le_one_iff_repairedILPFeasible` and its realizability/invalidity corollaries (`ILP.lean`).

## Source & Attribution

- **Title**: *On the foundations and extremal structure of the holographic entropy cone*
- **Author(s)**: David Avis, Sergio Hernández-Cuenca
- **Copyright**: Copyright © 2021 David Avis, Sergio Hernández-Cuenca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.07535 (`arXiv:2102.07535v4`); DOI: https://doi.org/10.1016/j.dam.2022.11.016; Discret. Appl. Math. 328 (2023) 16
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and corollaries in `arxiv4.tex` (`arXiv:2102.07535v4`), together with machine-checked counterexamples and adjusted formulations for five minor discrepancies and two side-condition clarifications found in the compiled LaTeX source (documented in [Formalization Notes](#formalization-notes) above).

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2102_07535`.
- **Canonical carriers**: Polyhedral cones, finitely generated and dual-finitely generated cones, faces, facets, extreme rays, supporting functionals, and Minkowski–Weyl decompositions are stated directly on `PointedCone ℝ E`, `PointedCone.FG`, `PointedCone.DualFG`, `PointedCone.IsFaceOf`, `PointedCone.IsFacetOf`, `PointedCone.IsExtremalRayGen`, and `Optimization.polyhedron` from `Mathlib`, `TauCeti`, and `PaperLib`.
- **Scope note**: The five open `problem` environments (in Sections 2, 4, 5, and 6), Section 6 solver workflows (Methods 1–2 and $H_5$ computations), and Appendices A–C numerical tables/examples are not numbered theorem claims; all 23 compiled definitions, lemmas, propositions, theorems, and corollaries (plus the general MMI inequality, $H_1$/$H_2$ descriptions, and the Carathéodory vertex bound (5.7)) are formalized.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2102_07535.lean` | Entry-point umbrella re-exporting all eight submodules |
| `Papers/arxiv_2102_07535/Defs.lean` | Core graph/cut definitions, submodularity, valid pairs, `hecCone` ($H_n$, Def. 1), `hecBoundCone` ($H_{N,n}$), `liftedCone` ($P_{N,n}$, Def. 2), SA, Araki–Lieb |
| `Papers/arxiv_2102_07535/Symmetry.lean` | Bulk contraction, monotonicity of $H_{N,n}$, zero-lifting (`zeroLiftSVec`), projection (`projSVec`), and $\mathrm{Sym}_{n+1}$ purification symmetry (`extSymAction`) |
| `Papers/arxiv_2102_07535/FullDim.lean` | Star graphs, $\det A^n = (-1)^{n+1}$, full-dimensionality of $H_n$ (Prop. 1), and explicit characterizations of $H_1$ and $H_2$ |
| `Papers/arxiv_2102_07535/Polyhedrality.lean` | Minimal minimum cuts (Thm. 1), intersecting-antichain bound $M(n)$ and $m(n) \le M(n)$ (Cor. 1), polyhedrality of $H_n$ (Cor. 2), and $H$/$V$-bootstrapping (Prop. 2 + formalization notes on (b)–(c)) |
| `Papers/arxiv_2102_07535/ExtremeRays.lean` | Polyhedrality and trivial extreme rays of $P_{N,n}$ (+ bulk-incidence formalization note/repair), ray projection/realization (Thm. 2, Cor. 3), slice polyhedron vertex realization (Thm. 3 + formalization note), zero-extension/zero-lifting of extreme rays (Props. 3–5 + formalization note/repair on Prop. 4), and Carathéodory bound (5.7) |
| `Papers/arxiv_2102_07535/Contraction.lean` | Weighted Hamming contractions, cut-atom partitions (Lemmas 1–2), contraction-map theorem (Thm. 4), and Table 1 monogamy of mutual information (MMI) |
| `Papers/arxiv_2102_07535/FacetLifting.lean` | Valid and facet inequalities, zero-lifting of valid inequalities (Prop. 6) and general MMI, balanced inequalities and $D^n$ (Lemma 3), trivial zero-lifting of balanced facets (Prop. 7), SA facet characterization (Prop. 8), superbalanced inequalities (Lemma 4 + non-empty $1 \le |I| \le 2$ note), and zero-lifting of superbalanced facets (Thm. 5) |
| `Papers/arxiv_2102_07535/ILP.lean` | Integer linear programming formulation $\mathrm{ILP}_{N,n}$ (Prop. 9): counterexample to literal eq. (5.3) and proof of the sharp repaired equivalence |

## Paper-to-Lean Correspondence

| Paper Item (`arxiv4.tex`) | Lean Declaration(s) (`Papers.arxiv_2102_07535.*`) | Module |
| --- | --- | --- |
| Definition 1 ($H_n$) | `hecCone`, `hecSet`, `IsRealizableIn`, `IsValidPair` | `Defs.lean` |
| Subadditivity & Araki–Lieb | `subadditivity_hecCone`, `arakiLieb_hecCone` | `Defs.lean` |
| $\mathrm{Sym}_{n+1}$ symmetry | `extSymAction`, `extSymAction_mem_hecCone`, `extSymAction_mem_hecBoundCone` | `Symmetry.lean` |
| Proposition 1 | `hecCone_linearSpan_eq_top`, `finrank_hecCone_linearSpan`, `det_starMatrix`, `det_starMatrixOrdered` | `FullDim.lean` |
| $H_1$ and $H_2$ cones | `mem_hecCone_one_iff`, `mem_hecCone_two_iff`, `isFacetOf_hecCone_two_sa` | `FullDim.lean` |
| Theorem 1 | `existsUnique_isMinimalMinCut`, `minimalMinCut_subset_iff`, `minimalMinCut_disjoint_iff`, `exists_compression_minimalMinCutUnion` | `Polyhedrality.lean` |
| Corollary 1 & lower bound in eq. (2.12) ($n \ge 2$) | `isRealizableIn_intersectingAntichainCount`, `minRealizationNum_le_M`, `minRealizationNum_le_two_pow`, `choose_lt_logb_intersectingAntichainCount` | `Polyhedrality.lean` |
| Corollary 2 | `hecBoundCone_fg`, `hecCone_eq_hecBoundCone_minRealizationNum`, `hecCone_fg`, `hecCone_dualFG` | `Polyhedrality.lean` |
| Proposition 2 | `isExtremalRayGen_of_le_of_mem`, `isFacetOf_of_le_of_linearSpan_eq`, `prop_H_counterexample_without_equal_span`, `eq_of_extremalRayGen_subset_rays_iff`, `extremalRays_eq_of_irredundant_iff` | `Polyhedrality.lean` |
| Definition 2 ($P_{N,n}$) | `liftedCone`, `liftedCone_dualFG`, `liftedCone_fg` | `Defs.lean`, `ExtremeRays.lean` |
| Trivial extreme rays of $P_{N,n}$ (Section 3.1) | `isExtremalRayGen_trivialNegSRay`, `isExtremalRayGen_trivialEdgeRay_iff`, `not_isExtremalRayGen_trivialEdgeRay_of_extTerm` | `ExtremeRays.lean` |
| Theorem 2 | `isValidPair_of_isExtremalRayGen_liftedCone_of_snd_ne_zero`, `mem_hecBoundCone_of_isExtremalRayGen_liftedCone_nontrivial`, `isRealizableIn_of_isExtremalRayGen_hecBoundCone`, `exists_weight_isExtremalRayGen_liftedCone` | `ExtremeRays.lean` |
| Corollary 3 | `hecCone_eq_hull_proj_nontrivial_extremalRays` | `ExtremeRays.lean` |
| Theorem 3 | `slicePolyhedron`, `exists_vertex_slicePolyhedron_realizing`, `exists_vertex_slicePolyhedron` | `ExtremeRays.lean` |
| Proposition 3 | `isExtremalRayGen_zeroExtend`, `liftedCone_eq_map_contractBulk` | `ExtremeRays.lean` |
| Proposition 4 | `isExtremalRayGen_zeroLiftPair`, `prop_raylift_counterexample_trivialNegSRay` | `ExtremeRays.lean` |
| Proposition 5 | `isExtremalRayGen_zeroLiftSVec`, `hecCone_eq_map_projSVec` | `ExtremeRays.lean`, `Symmetry.lean` |
| Lemma 1 | `cutOfBoolFun_term_iff`, `cutOfBoolFun_isCutFor` | `Contraction.lean` |
| Lemma 2 | `cutEdges_minimalMinCut_eq_biUnion`, `cutWeight_minimalMinCut_eq_sum_sym2` | `Contraction.lean` |
| Theorem 4 & Table 1 | `thm_contraction`, `mmi_valid_three` | `Contraction.lean` |
| Proposition 6 & eq. (4.3) | `zeroLiftIneq_valid`, `zeroLiftIneq_succ_valid`, `mmi_valid_general` | `FacetLifting.lean` |
| Lemma 3 | `isBalanced_iff_mulVec_eq_zero` | `FacetLifting.lean` |
| Proposition 7 | `trivialZeroLiftIneq_isFacetIneq` | `FacetLifting.lean` |
| Proposition 8 | `isFacetIneq_singletonSA`, `isFacetIneq_saIneqVec_iff`, `isFacetIneq_extSymAction_saIneqVec_iff` | `FacetLifting.lean` |
| Lemma 4 | `isSuperbalanced_iff_qTilde_eq_zero`, `qTilde_swap_last`, `mmi_isSuperbalanced`, `qTilde_mmi_empty_ne_zero` | `FacetLifting.lean` |
| Theorem 5 | `zeroLiftIneq_isSuperbalanced_facet`, `zeroLiftIneq_succ_isSuperbalanced_facet` | `FacetLifting.lean` |
| Proposition 9 | `prop_ilp_literal_counterexample`, `not_literalILPFeasible_of_three_le`, `isValidPair_and_le_one_iff_repairedILPFeasible` | `ILP.lean` |
| Carathéodory bound, eq. (5.7) | `caratheodory_hecCone`, `minRealizationNum_le_caratheodory` | `ExtremeRays.lean` |
