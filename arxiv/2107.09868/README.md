# Simplicial-like Identities for The Paths and The Regular Paths on Discrete Sets (`arXiv:2107.09868v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies encountered while formalizing Shiquan Ren, *"Simplicial-like Identities for The Paths and The Regular Paths on Discrete Sets"*, `arXiv:2107.09868v1` (`main.tex`). Each item cites the compiled source location in `arXiv:2107.09868v1`, explains the mathematical discrepancy, and references both the compiling `Fin 3` counterexample and the sharp amended statement in `namespace Papers.arxiv_2107_09868`.

### 1. Double-Sum Index Bounds in Corollary 2.8 (`main.tex:753–759`, `arXiv:2107.09868v1`)

- **Source statement (`arXiv:2107.09868v1`, Subsection 2.3, Corollary 2.8, `main.tex:753–759`)**:
  On $\Lambda_n(V)$, Corollary 2.8 writes
  $$\sum_{i,j=0}^n \frac{\partial_i}{\partial v} \circ \frac{\partial_j}{\partial u} = -\sum_{i,j=0}^n \frac{\partial_j}{\partial u} \circ \frac{\partial_i}{\partial v}, \qquad \sum_{i,j=0}^n d_i v \circ d_j u = -\sum_{i,j=0}^n d_j u \circ d_i v$$
  as a coordinate restatement of Lemma 2.7.
- **Note**:
  For an input in $\Lambda_n(V)$, the inner partial derivative $\frac{\partial_j}{\partial u} : \Lambda_n(V) \to \Lambda_{n-1}(V)$ runs over $0 \le j \le n$ while the outer partial derivative $\frac{\partial_i}{\partial v} : \Lambda_{n-1}(V) \to \Lambda_{n-2}(V)$ runs over $0 \le i \le n - 1$ (for $n \ge 1$). Dually, the inner partial differentiation $d_j u : \Lambda_n(V) \to \Lambda_{n+1}(V)$ runs over $0 \le j \le n + 1$ while the outer partial differentiation $d_i v : \Lambda_{n+1}(V) \to \Lambda_{n+2}(V)$ runs over $0 \le i \le n + 2$. Truncating the co-boundary double sum to $0 \le i, j \le n$ omits the final insertion slots and breaks anti-commutativity: on $V = \mathrm{Fin}\,3$ at $n = 1$ with $u = 0, v = 1$, and $p = (2, 2)$, the two truncated sums do not sum to zero.
- **Counterexample**: `Papers.arxiv_2107_09868.counterexample_cor_2_5_y_diffCoord` (`Papers/arxiv_2107_09868/WeightedBoundary.lean`).
- **Amended statements**: `Papers.arxiv_2107_09868.sum_partialCoord_comp_partialCoord`, `Papers.arxiv_2107_09868.sum_partialCoordSucc_comp_partialCoordSucc`, and `Papers.arxiv_2107_09868.sum_diffCoord_comp_diffCoord` (`Papers/arxiv_2107_09868/WeightedBoundary.lean`).

### 2. Join-Seam Slot Multiplicity in the Co-Boundary Newton–Leibniz Formula (Proposition 2.12, eq. `(2.20)`, `main.tex:894–902, 962–964`, `arXiv:2107.09868v1`)

- **Source statement (`arXiv:2107.09868v1`, Subsection 2.3, Proposition 2.12, eq. `(2.20)`, `main.tex:899–901`, and summary item `(iii)'`, `main.tex:962–964`)**:
  For $\xi \in \Lambda_n(V)$ and $\eta \in \Lambda_m(V)$, eq. `(2.20)` states
  $$d^f(\xi * \eta) = d^f(\xi) * \eta + (-1)^{n+1} \xi * d^f(\eta).$$
- **Note**:
  While the boundary derivation rule eq. `(2.19)` holds for all $n, m \ge 0$ (`weightedBoundarySucc_pathJoin_general`) because the $(n + 1) + (m + 1) = n + m + 2$ vertices of $\xi * \eta \in \Lambda_{n+m+1}(V)$ partition cleanly between $\xi$ and $\eta$, the co-boundary operator $d^f$ sums over $n + m + 3$ insertion slots on $\Lambda_{n+m+1}(V)$, whereas $d^f(\xi) * \eta$ ($n + 2$ slots) and $(-1)^{n+1} \xi * d^f(\eta)$ ($m + 2$ slots) together contain $n + m + 4$ summands. Specifically, both $d_{n+1}^f(\xi) * \eta$ and $(-1)^{n+1} \xi * d_0^f(\eta)$ insert a weighted vertex $w \in V$ at the join seam between $\xi$ and $\eta$ with the same sign $(-1)^{n+1}$, counting the seam term twice.
- **Counterexample**: `Papers.arxiv_2107_09868.counterexample_prop_2_5_0_coboundary` (`Papers/arxiv_2107_09868/WeightedBoundary.lean`), on $V = \mathrm{Fin}\,3$, $f = \chi_0$, $n = m = 0$, $\xi = e_{(1)}$, $\eta = e_{(2)}$.
- **Amended statements**: `Papers.arxiv_2107_09868.weightedCoboundary_pathJoin` (subtracting the duplicated seam term $(-1)^{n+1} \xi * \left(\sum_{w \in V} f(w) e_{(w)}\right) * \eta$) and `Papers.arxiv_2107_09868.weightedCoboundary_pathJoin_eq_sum_init` (restricting the first factor to $0 \le i \le n$) (`Papers/arxiv_2107_09868/WeightedBoundary.lean`).

### 3. Alternating Sign on the Diagonal Branches of Proposition 2.13 (`main.tex:1029–1048`, `arXiv:2107.09868v1`)

- **Source statement (`arXiv:2107.09868v1`, Subsection 2.4, Proposition 2.13, `main.tex:1036–1042`)**:
  For the constant-$1$ weighted face map $\partial_i^1$ and simplicial degeneracy $s_j$, the second identity is written as
  $$\partial_i^1 s_j = \begin{cases} s_{j-1} \partial_i^1, & i < j, \\ \mathrm{id}, & i = j, j + 1, \\ -s_j \partial_{i-1}, & i > j + 1. \end{cases}$$
- **Note**:
  By eq. `(2.21)`, the unsigned simplicial face map is $\delta_i = (-1)^i \partial_i^1$, while $s_j$ in eq. `(2.22)` is unsigned. Because $\delta_j s_j = \delta_{j+1} s_j = \mathrm{id}$, multiplying by $(-1)^i$ gives $\partial_j^1 s_j = (-1)^j \mathrm{id}$ and $\partial_{j+1}^1 s_j = (-1)^{j+1} \mathrm{id}$ (which equals $-\mathrm{id}$ whenever $i$ is odd; in addition, $i$ ranges over $0 \le i \le n + 1$ and the $i > j + 1$ branch carries superscript $1$ on $\partial_{i-1}^1$).
- **Counterexamples**: `Papers.arxiv_2107_09868.counterexample_prop_2_5_1_diag` ($i = j = 1$) and `Papers.arxiv_2107_09868.counterexample_prop_2_5_1_succ` ($j = 0, i = 1$) on $V = \mathrm{Fin}\,3$ at $n = 1$ (`Papers/arxiv_2107_09868/WeightedSimplicial.lean`).
- **Amended statements**: `Papers.arxiv_2107_09868.weightedFaceSucc_const_one_comp_simplicialDegeneracy_castSucc`, `Papers.arxiv_2107_09868.weightedFaceSucc_const_one_comp_simplicialDegeneracy_succ`, `Papers.arxiv_2107_09868.weightedFaceSucc_const_one_comp_simplicialDegeneracy_of_lt`, and `Papers.arxiv_2107_09868.weightedFaceSucc_const_one_comp_simplicialDegeneracy_of_gt` (`Papers/arxiv_2107_09868/WeightedSimplicial.lean`).

### 4. Basis-Element Dependence on the Diagonal Branch of Theorem 3.1(ii) (`main.tex:1195–1201`, `arXiv:2107.09868v1`)

- **Source statement (`arXiv:2107.09868v1`, Subsection 3.1, Theorem 3.1(ii), `main.tex:1195–1201`)**:
  For $i = j$, Theorem 3.1(ii) writes $\tilde{\partial}_i^f \circ \tilde{d}_j^g = \langle f, g \rangle^{V \setminus \{v_{j-1}, v_j\}} \mathrm{id}$ on $\mathcal{R}_n(V)$ (with boundary conventions $V \setminus \{v_0\}$ at $j = 0$ and $V \setminus \{v_n\}$ at $j = n + 1$).
- **Note**:
  As shown in the paper's proof (`main.tex:1245`), for each regular elementary $n$-path $p = v_0 \cdots v_n$, $(\tilde{\partial}_j^f \circ \tilde{d}_j^g)([e_p]) = \langle f, g \rangle^{V \setminus \{v_{j-1}, v_j\}} [e_p]$. Because the excluded neighbor set $\{v_{j-1}, v_j\}$ depends on the basis path $p$, the operator $\tilde{\partial}_j^f \circ \tilde{d}_j^g$ is diagonal in the regular-path basis rather than a single path-independent scalar multiple $c \cdot \mathrm{id}_{\mathcal{R}_n(V)}$.
- **Counterexample**: `Papers.arxiv_2107_09868.counterexample_thm_3_1_1_not_scalar_id` on $V = \mathrm{Fin}\,3$, $n = 0, j = 0$, $f = g = \chi_0$ (`Papers/arxiv_2107_09868/RegularSimplicial.lean`).
- **Amended statements**: `Papers.arxiv_2107_09868.regularWeightedFaceSucc_comp_regularWeightedCoface_eq` (via the basis-diagonal linear map `regularDiagInner`) and `Papers.arxiv_2107_09868.regularWeightedFaceSucc_regularWeightedCoface_regElemPath` (`Papers/arxiv_2107_09868/RegularSimplicial.lean`).

### 5. Regular Boundary Anti-Commutators in Lemma 3.2, Proposition 3.3, and Remark 6 (`main.tex:1395–1461, 1528–1556`, `arXiv:2107.09868v1`)

- **Source statements (`arXiv:2107.09868v1`, Subsection 3.2, Lemma 3.2 eq. `(3.4)`, Proposition 3.3 eq. `(3.12)`, and Remark 6, `main.tex:1397–1404, 1530–1537, 1554–1556`)**:
  Lemma 3.2 eq. `(3.4)` and Proposition 3.3 eq. `(3.12)` express $\left(\frac{\tilde{\partial}}{\partial v}, \frac{\tilde{\partial}}{\partial u}\right)(v_0 \cdots v_n)$ and $(\tilde{\partial}^f, \tilde{\partial}^g)(v_0 \cdots v_n)$ as sums skew-symmetric in $(u, v)$, and Remark 6 concludes that neither $(\tilde{\partial}^f, \tilde{\partial}^g)$ nor $(\tilde{d}^f, \tilde{d}^g)$ vanishes in general.
- **Note**:
  When adding eqs. `(3.6)` and `(3.7)` at `main.tex:1451` (alongside the regularity factor in `main.tex:1426`), a minus sign was introduced before the second sum, turning the diagonal contribution into a commutator rather than an anti-commutator. On $V = \mathrm{Fin}\,3$, $n = 2$, $p = (0, 1, 2)$, and $u = 0, v = 1$, the right-hand side of eq. `(3.4)` evaluates to $2[e_{(2)}] \neq 0$, whereas $\left(\frac{\tilde{\partial}}{\partial 1} \circ \frac{\tilde{\partial}}{\partial 0} + \frac{\tilde{\partial}}{\partial 0} \circ \frac{\tilde{\partial}}{\partial 1}\right)([e_{(0,1,2)}]) = [e_{(2)}] - [e_{(2)}] = 0$. Structurally, $\partial^f(I_{m+1}(V)) \subseteq I_m(V)$ for every $f : V \to \mathbb{R}$, and by Euclidean adjointness $d^f(\mathcal{R}_n^{\mathrm{sub}}(V)) \subseteq \mathcal{R}_{n+1}^{\mathrm{sub}}(V)$ as well; consequently both $(\tilde{\partial}^f, \tilde{\partial}^g) = 0$ and $(\tilde{d}^f, \tilde{d}^g) = 0$ hold identically on $\mathcal{R}_*(V)$ (note that eqs. `(3.5)` and `(3.13)` for $(\tilde{d}v, \tilde{d}u)$ and $(\tilde{d}^f, \tilde{d}^g)$ remain valid identities because their right-hand sides also telescope to $0$ in $\mathcal{R}_{n+2}(V)$).
- **Counterexamples**: `Papers.arxiv_2107_09868.counterexample_lemma_3_2_1_eq_a` and `Papers.arxiv_2107_09868.counterexample_prop_3_2_88_eq_aa` (`Papers/arxiv_2107_09868/RegularBoundary.lean`).
- **Amended statements**: `Papers.arxiv_2107_09868.regularPartialAnticommutatorSuccSucc_regElemPath_eq_repairedSum`, `Papers.arxiv_2107_09868.regularBoundaryAnticommutatorSuccSucc_regElemPath_eq_repairedSum`, `Papers.arxiv_2107_09868.regularBoundaryAnticommutator_eq_zero`, `Papers.arxiv_2107_09868.regularCoboundaryAnticommutator_eq_zero`, together with the verbatim co-boundary sum identities `Papers.arxiv_2107_09868.regularDiffAnticommutator_regElemPath_eq_sum` and `Papers.arxiv_2107_09868.regularCoboundaryAnticommutator_regElemPath_eq_sum` (`Papers/arxiv_2107_09868/RegularBoundary.lean`).

## Source & Attribution

- **Title**: *Simplicial-like Identities for The Paths and The Regular Paths on Discrete Sets*
- **Author(s)**: Shiquan Ren
- **Copyright**: Copyright © 2021 Shiquan Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09868 (`arXiv:2107.09868v1`); arXiv math.AT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2107.09868v1` (Sections 2 and 3; Section 1 is introductory motivation) in Lean 4 inside `namespace Papers.arxiv_2107_09868`. Every definition, lemma, proposition, theorem, and corollary in the compiled preprint is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars and no unproved conditional hypotheses. Statement discrepancies identified during formalization are documented with `Fin 3` counterexamples and sharp amended statements in `## Formalization Notes`.

## Underlying Shared Carriers

General path-complex and simplicial background used by the paper is provided in `PaperLib`:

- `PaperLib/Combinatorics/Digraph/PathComplex/PathAlgebra.lean`: elementary $n$-paths `PathComplex.ElementaryPath`, path complexes `PathComplex.Complex` (including `PathComplex.Complex.ofDigraph` on `Digraph V`), augmented path spaces `PathComplex.PathSpace`, `PathComplex.EmptyPathSpace`, `PathComplex.PathSpaceAt`, graded path algebra `PathComplex.GradedPathSpace` with join product `PathComplex.pathJoin`, and Euclidean path inner product `PathComplex.pathInner`.
- `PaperLib/Combinatorics/Digraph/PathComplex/RegularPath.lean`: regular elementary paths `PathComplex.IsRegularPath`, irregular and regular subspaces `PathComplex.irregularSubmodule` and `PathComplex.regularSubmodule`, orthogonal decomposition, regular quotient spaces `PathComplex.RegularPathSpace` ($\mathcal{R}_n(V) = \Lambda_n(V) / I_n(V)$), canonical projection and section `PathComplex.regularProj` and `PathComplex.regularLift`, dimension formula `PathComplex.finrank_regularPathSpace`, and induced regular join `PathComplex.regPathJoin`.
- `PaperLib/Combinatorics/Digraph/PathComplex/Simplicial.lean`: classical unsigned simplicial face and degeneracy maps `PathComplex.simplicialFace` and `PathComplex.simplicialDegeneracy`, degeneracy vanishing modulo $I_*(V)$, and classical simplicial identities.

## Section-to-Module Mapping

| Paper Section (`arXiv:2107.09868v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2107_09868`) |
|:--- |:--- |:--- |
| Shared definitions (§2.1–§2.3, §3.1–§3.2) | `Papers/arxiv_2107_09868/Defs.lean` | `kroneckerDelta`, `complementDelta`, `vertexIndicator`, `partialCoord`, `diffCoord`, `weightedFace`, `weightedCoface`, `vertexInner`, `vertexL2Norm`, `weightedBoundary`, `weightedCoboundary`, `partialOp`, `diffOp`, `regularWeightedFace`, `regularWeightedCoface`, `regularDiagInner`, `regularWeightedBoundary`, `regularWeightedCoboundary`, `regularPartial`, `regularDiff` |
| §2 Intro, §2.1, §2.2 & §2.4 | `Papers/arxiv_2107_09868/WeightedSimplicial.lean` | `gradedPathJoin_smul_smul`, `gradedPathJoin_mul_assoc`, `partialCoord_comp_partialCoord`, `partialCoordSucc_comp_diffCoord`, `diffCoord_comp_diffCoord`, `vertexInner_eq_euclideanSpace_inner`, `weightedFaceSucc_elemPath` & `weightedCoface_elemPath`, `weightedFace_comp_weightedFace` / `weightedFaceSucc_comp_weightedCoface` / `weightedCoface_comp_weightedCoface` (Main Result I, Theorem 2.5), `weightedFaceSucc_comp_weightedCoface_self`, `weightedFaceSucc_const_one_comp_simplicialDegeneracy_castSucc` |
| §2.3 Weighted boundary & co-boundary calculus | `Papers/arxiv_2107_09868/WeightedBoundary.lean` | `partialOp_comp_partialOp` & `diffOp_comp_diffOp`, `sum_partialCoord_comp_partialCoord` & `sum_diffCoord_comp_diffCoord`, `weightedBoundary_comp_weightedBoundary` & `weightedCoboundary_comp_weightedCoboundary`, `pathInner_partialOpSucc`, `pathInner_weightedBoundarySucc`, `weightedBoundarySucc_pathJoin_general` & `weightedCoboundary_pathJoin`, `boundaryExteriorAlgHom`, `coboundaryExteriorAlgHom` |
| §3 Intro & §3.1 Regular weighted face/co-face maps | `Papers/arxiv_2107_09868/RegularSimplicial.lean` | `regularWeightedFaceSucc_regElemPath_internal`, `regularProj_comp_simplicialDegeneracy_eq_zero`, `regularWeightedCoface_regElemPath`, `regularWeightedFace_comp_regularWeightedFace` / `regularWeightedFaceSucc_comp_regularWeightedCoface_of_le_sub_two` / `regularWeightedFaceSucc_comp_regularWeightedCoface_eq` / `regularWeightedFaceSucc_comp_regularWeightedCoface_of_add_two_le` / `regularWeightedCoface_comp_regularWeightedCoface` (Main Result II, Theorem 3.1), adjacent-index sharpness witnesses |
| §3.2 Regular weighted boundary operators & anti-commutators | `Papers/arxiv_2107_09868/RegularBoundary.lean` | `weightedBoundarySucc_mem_irregularSubmodule`, `weightedCoboundary_mem_regularSubmodule`, `regularPathInner_regularWeightedCoboundary`, `regularBoundaryAnticommutator_eq_zero`, `regularCoboundaryAnticommutator_eq_zero`, `regularDiffAnticommutator_regElemPath_eq_sum`, `regularCoboundaryAnticommutator_regElemPath_eq_sum`, `regularPartialAnticommutatorSuccSucc_regElemPath_eq_repairedSum` |
