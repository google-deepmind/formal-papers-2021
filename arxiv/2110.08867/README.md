# The Covering Dimension of the Sorgenfrey Plane (`arXiv:2110.08867v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ol'ga Sipacheva, *The Covering Dimension of the Sorgenfrey Plane*
(`arXiv:2110.08867v2`).

## Formalization Notes

Discrepancies and typographical notes observed in `main.tex`
(Ol'ga Sipacheva, *The Covering Dimension of the Sorgenfrey Plane*,
[`arXiv:2110.08867v2`](https://arxiv.org/abs/2110.08867)) are documented below together with exact
source locations, mathematical explanations, compiling Lean 4 counterexamples, and the repairs
used in the formalization.

---

### 1. Complementing $n + 1$ Arbitrary Disjoint Bernstein Sets (Proof of Theorem, lines 181–183)

1. **Source location**: `arXiv:2110.08867v2`, `main.tex`,
   Proof of Theorem, lines 181–183.
2. **Explanation**:
   At lines 181–183, the proof states:
   > "We take disjoint Bernstein sets $B_1, \dots, B_{n+1}$ and put
   > $B_{n+2} = \mathbb{R} \setminus (B_1 \cup \dots \cup B_{n+1})$; clearly, $B_{n+2}$ is a
   > Bernstein set as well."

   When $n = 0$, $B_1$ is a single Bernstein set and $B_2 = \mathbb{R} \setminus B_1$ is indeed a
   Bernstein set. However, for any $n \ge 1$, taking $n + 1$ *arbitrary* pairwise disjoint
   Bernstein sets does not guarantee that their complement in $\mathbb{R}$ is a Bernstein set:
   for $n = 1$, if $B_1$ is any Bernstein set and $B_2 = \mathbb{R} \setminus B_1$, then $B_1$ and
   $B_2$ are disjoint Bernstein sets whose complement
   $B_3 = \mathbb{R} \setminus (B_1 \cup B_2) = \emptyset$ fails to meet any uncountable closed
   subset of $\mathbb{R}$ (and similarly removing a single point from $B_1$ leaves $B_3$ a
   singleton).
3. **Compiling Lean counterexamples**
   ([`Papers/arxiv_2110_08867/ErrataCounterexamples.lean`](Papers/arxiv_2110_08867/ErrataCounterexamples.lean),
   `PaperLib/SetTheory/Descriptive/BernsteinPartition.lean`):
   - `Papers.arxiv_2110_08867.exists_two_disjoint_bernstein_sets_compl_not_bernstein`
   - `Descriptive.exists_two_disjoint_isBernsteinSet_sdiff_not_isBernsteinSet`
4. **Repair**
   (`PaperLib/SetTheory/Descriptive/BernsteinPartition.lean`,
   [`Papers/arxiv_2110_08867/SorgenfreyPlaneDim.lean`](Papers/arxiv_2110_08867/SorgenfreyPlaneDim.lean)):
   By Fact 2 (Sierpiński–Lusin, `Descriptive.exists_fin_pairwiseDisjoint_isBernsteinSet`), select
   $n + 2$ pairwise disjoint Bernstein sets $A_0, \dots, A_{n+1} \subseteq \mathbb{R}$ first, and
   set $B_i = A_i$ for $i \le n$ and $B_{n+1} = \mathbb{R} \setminus \bigcup_{i=0}^n A_i$; then
   $A_{n+1} \subseteq B_{n+1}$ and $A_0 \subseteq \mathbb{R} \setminus B_{n+1}$ ensure that
   $B_{n+1}$ is also a Bernstein set (`Descriptive.exists_fin_succ_partition_isBernsteinSet_real`).

---

### 2. Reversed Monotonicity Display for $B_i(k)$ (Proof of Theorem, line 200)

1. **Source location**: `arXiv:2110.08867v2`, `main.tex`,
   Proof of Theorem, line 200 (cf. lines 219 and 225).
2. **Explanation**:
   Line 199 defines $B_i(k) = \{x \in B_i : [x, x + \frac{1}{k}) \times [-x, -x + \frac{1}{k}) \subset V_i\}$,
   and line 200 writes:
   > "Obviously, $B_i(k) \subset B_i(m)$ for $m \le k$."

   For $m \le k$ (positive integers), $\frac{1}{k} \le \frac{1}{m}$, so the smaller rectangle
   $[x, x + \frac{1}{k}) \times [-x, -x + \frac{1}{k})$ is contained in
   $[x, x + \frac{1}{m}) \times [-x, -x + \frac{1}{m})$. Consequently, $x \in B_i(m)$ implies
   $x \in B_i(k)$, i.e., $B_i(m) \subseteq B_i(k)$ for $m \le k$ (the direction actually used by
   the proof later at lines 219 and 225, where it writes $B_j(k) \subset B_j(m)$ for $k \le m$ and
   $B_i(k_i) \subset B_i(k)$ for $k \ge k_i$). Even when $B$ is a Bernstein partition of
   $\mathbb{R}$ and $\mathscr{V}$ is a genuine open shrinking of $\mathscr{U}$ covering
   $S \times S$, $B_i(k) \subseteq B_i(m)$ can fail for $m < k$ (for $n = 0$, $m = 0 < 1 = k$,
   and $x \in B_0$, deleting the single closed point $(x + \frac{3}{4}, -x)$ from $U_1$ leaves
   $\mathscr{V} = \{U_0, U_1 \setminus \{(x + \frac{3}{4}, -x)\}, U_2\}$ an open shrinking covering
   $S \times S$ with $x \in B_0(1) \setminus B_0(0)$).
3. **Compiling Lean counterexample and monotonicity theorem**
   ([`Papers/arxiv_2110_08867/ErrataCounterexamples.lean`](Papers/arxiv_2110_08867/ErrataCounterexamples.lean),
   [`Papers/arxiv_2110_08867/SorgenfreyPlaneDim.lean`](Papers/arxiv_2110_08867/SorgenfreyPlaneDim.lean)):
   - `Papers.arxiv_2110_08867.not_sorgenfreyBoxRadiusSet_antitone`
   - `Papers.arxiv_2110_08867.sorgenfreyBoxRadiusSet_mono`

---

### 3. Formalization Note: Interval Endpoint Subscript Slip (Proof of Theorem, line 220)

1. **Source location**: `arXiv:2110.08867v2`, `main.tex`,
   Proof of Theorem, line 220.
2. **Explanation**:
   Line 220 writes:
   > "Let $(a_j, b_i) \subset (a_{j-1}, b_{j-1})$ be a nonempty interval for which
   > $\overline{B_j(k_j) \cap (a_j, b_j)} = [a_j, b_j]$."

   Here $(a_j, b_i)$ is a typographical slip for $(a_j, b_j)$, as confirmed by the immediately
   following closure equation on $(a_j, b_j)$ and the nested sequence
   $(a_1, b_1) \supset \dots \supset (a_{n+2}, b_{n+2})$ at line 202. The formalization uses
   `(a j, b j)` throughout (`Papers.arxiv_2110_08867.exists_nested_intervals_dense_inter`).

## Source & Attribution

- **Title**: *The Covering Dimension of the Sorgenfrey Plane*
- **Author(s)**: Ol'ga Sipacheva
- **Copyright**: Copyright © 2021 Ol'ga Sipacheva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08867 (`arXiv:2110.08867v2`; `main.tex`, arXiv `math.GN`, 2021-10-17; no journal DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  canonical URL `https://creativecommons.org/licenses/by/4.0/`, legal code
  `https://creativecommons.org/licenses/by/4.0/legalcode`
- **Disclaimer of Warranties**: The source work and this formalization are provided without
  warranties (see Section 5 of CC BY 4.0 at
  `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules
  (`Papers/arxiv_2110_08867/*.lean`) and this `README.md` are an AI-generated formalization
  adapted from the source preprint, translating the definitions, theorem statements, and proofs
  into Lean 4 and documenting statement and typographical discrepancies in
  `## Formalization Notes`. No endorsement by or affiliation with Ol'ga Sipacheva is implied.

## Scope

- **Scope**: Formalizes all definitions, introductory properties, cited foundational facts
  (Charalambous's open-shrinking characterization, Sierpiński–Lusin disjoint Bernstein partitions,
  and Kuratowski's second-category theorem for Bernstein sets), the main theorem proving
  $\dim(S \times S) = \infty$ for the Sorgenfrey plane $S \times S$, and the closing remark
  proving $\dim(N) = \infty$ for the Niemytzki (Moore) tangent-disk plane $N$ in
  `arXiv:2110.08867v2` (`main.tex`). Historical background on
  strong zero-dimensionality of arbitrary powers $S^\kappa$ (Morita / Terasawa 1972; Wage 1978,
  mentioned in the introduction at lines 138–140 without proof and not used in the proof of the
  main theorem) is not formalized; the single-factor consequence $\dim_0(S) = 0$ is proved directly.
- **Shared library foundations**: General dimension-theoretic and descriptive-set-theoretic
  concepts (`TopologicalSpace.coverOrder`, `TopologicalSpace.cozeroCoveringDim`,
  `TopologicalSpace.coveringDim_le_iff_forall_isOpen_cover_exists_shrinking`,
  `TopologicalSpace.normalSpace_of_coveringDim_eq_zero`,
  `TopologicalSpace.cozeroCoveringDim_stoneCech`,
  `Descriptive.exists_continuum_pairwiseDisjoint_isBernsteinSet`, and
  `Descriptive.IsBernsteinSet.not_isMeagre_inter_isOpen`) live in
  `PaperLib/Topology/Dimension/` and `PaperLib/SetTheory/Descriptive/`.
- **Source discrepancies**: Three minor discrepancies in `arXiv:2110.08867v2` (complementing
  $n + 1$ arbitrary disjoint Bernstein sets when $n \ge 1$, the reversed monotonicity display
  $B_i(k) \subset B_i(m)$ for $m \le k$ at line 200, and the typographical slip $(a_j, b_i)$ at
  line 220) are documented with compiling counterexamples and repairs in `## Formalization Notes`.

## Module Architecture

| Module | Lines | Mathematical Role |
|:--- | ---: |:--- |
| `PaperLib/SetTheory/Descriptive/BernsteinPartition.lean` | 394 | Sierpiński–Lusin construction of $2^{\aleph_0}$ pairwise disjoint Bernstein sets and finite $(n + 2)$-partitions, Kuratowski's second-category theorem on nonempty open sets and real intervals, and sharpness witnesses |
| `PaperLib/Topology/Dimension/CozeroCoveringDimension.lean` | 989 | Order of a cover (`coverOrder`, `setCoverOrder`), open-shrinking equivalence for `coveringDim`, normality from $\dim X = 0$, Katětov cozero covering dimension `cozeroCoveringDim`, normal coincidence, and Stone–Čech identities $\dim_0 X = \dim_0(\beta X) = \dim(\beta X)$ |
| [`Papers/arxiv_2110_08867/SorgenfreyProperties.lean`](Papers/arxiv_2110_08867/SorgenfreyProperties.lean) | 521 | Introductory properties $\mathrm{ind}(S) = \mathrm{ind}(S^\omega) = 0$, $\dim(S) = \dim_0(S) = 0$, closed discrete anti-diagonal $D \subseteq S \times S$, non-normality of $S \times S$, $\mathrm{Ind}(S \times S) = \infty$, $\dim(S \times S) > 0$, and the Baire-category nested-interval density lemma |
| [`Papers/arxiv_2110_08867/SorgenfreyPlaneDim.lean`](Papers/arxiv_2110_08867/SorgenfreyPlaneDim.lean) | 439 | Bernstein open cover $\mathscr{U} = \{U_0, \dots, U_{n+2}\}$ of $S \times S$, shrinking trace and radius exhaustions $B_i(k)$, exact order $\mathrm{ord}\,\mathscr{V} = n + 1$, and main theorem $\dim(S \times S) = \infty$ |
| [`Papers/arxiv_2110_08867/NiemytzkiPlane.lean`](Papers/arxiv_2110_08867/NiemytzkiPlane.lean) | 589 | Niemytzki tangent-disk plane `NiemytzkiPlane`, Hausdorff and closed-discrete boundary properties, Bernstein tangent-disk cover, and remark theorem $\dim(N) = \infty$ |
| [`Papers/arxiv_2110_08867/ErrataCounterexamples.lean`](Papers/arxiv_2110_08867/ErrataCounterexamples.lean) | 165 | Compiling counterexamples refuting the $n = 1$ complement claim (`main.tex:181–183`) and antitonicity of $B_i(k)$ (`main.tex:200`) |

## Source Correspondence

All line numbers refer to `main.tex` (`arXiv:2110.08867v2`).

| Source Item | Lean Declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Definition 1: Order of a family $\mathrm{ord}\,\mathscr{F}$ (lines 98–104) | `TopologicalSpace.coverOrder`, `TopologicalSpace.setCoverOrder`, `coverOrder_eq_bot_iff`, `coverOrder_le_iff`, `coverOrder_eq_top_iff`, `coverOrder_eq_iff`, `coverOrder_le_iff_forall_ncard_le`, `coverOrder_eq_iff_forall_ncard_le` | `CozeroCoveringDimension` | Values in `WithBot ℕ∞` (`⊥ = -1`) |
| Definition 2: Covering & cozero covering dimension $\dim X$, $\dim_0 X$ (lines 109–114) | `TopologicalSpace.coveringDim`, `TopologicalSpace.HasCozeroCoveringDimLT`, `TopologicalSpace.HasCozeroCoveringDimLE`, `TopologicalSpace.cozeroCoveringDim`, `TopologicalSpace.HasFiniteCozeroCoveringDim`, `cozeroCoveringDim_le_iff_forall_cozero_refinement` | `CoveringDimension`, `CozeroCoveringDimension` | Normal coincidence proved in `cozeroCoveringDim_eq_coveringDim_of_normalSpace` |
| Introductory properties of $\dim$ and $\dim_0$ (lines 126–132) | `TopologicalSpace.normalSpace_of_coveringDim_le_zero`, `TopologicalSpace.normalSpace_of_coveringDim_eq_zero`, `TopologicalSpace.cozeroCoveringDim_stoneCech`, `TopologicalSpace.cozeroCoveringDim_eq_coveringDim_stoneCech`, `TopologicalSpace.coveringDim_stoneCech_eq_cozeroCoveringDim` | `CozeroCoveringDimension` | $\dim X = 0 \implies X$ normal; $\dim_0 X = \dim_0(\beta X) = \dim(\beta X)$ |
| Introductory properties of $S$, $S^\omega$, $S \times S$ (lines 134–141) | `smallInductiveDimension_sorgenfreyLine`, `smallInductiveDimension_nat_pi_sorgenfreyLine`, `lindelofSpace_sorgenfreyLine`, `coveringDim_sorgenfreyLine`, `cozeroCoveringDim_sorgenfreyLine`, `sorgenfreyAntiDiagonal`, `isClosed_subset_sorgenfreyAntiDiagonal`, `not_normalSpace_sorgenfreyPlane`, `largeInductiveDimension_sorgenfreyPlane`, `coveringDim_pos_sorgenfreyPlane` | `SorgenfreyProperties` | Uses `SorgenfreyLine` and inductive/covering dimension APIs |
| Fact 1 (Charalambous Prop. 2.10, lines 154–158) | `TopologicalSpace.coveringDim_le_iff_forall_isOpen_cover_exists_shrinking`, `TopologicalSpace.coveringDim_le_iff_forall_isOpen_cover_exists_refinement` | `CozeroCoveringDimension` | Proved across all `d : WithBot ℕ∞` |
| Fact 2 (Sierpiński–Lusin, lines 168–171) | `Descriptive.exists_continuum_pairwiseDisjoint_isBernsteinSet`, `Descriptive.exists_fin_pairwiseDisjoint_isBernsteinSet`, `Descriptive.exists_fin_succ_partition_isBernsteinSet`, `Descriptive.exists_continuum_pairwiseDisjoint_isBernsteinSet_real`, `Descriptive.exists_fin_succ_partition_isBernsteinSet_real` | `BernsteinPartition` | Transfinite recursion of length $\mathfrak{c}$ |
| Fact 3 (Kuratowski, lines 173–176) | `Descriptive.IsBernsteinSet.not_isMeagre_inter_isOpen`, `not_isMeagre_inter_Ioo`, `not_isMeagre_inter_Icc`, `not_isMeagre_inter_Ico`, `not_isMeagre_inter_Ioc` | `BernsteinPartition` | Proved via `TauCeti.mycielski` on open subspaces |
| **Main Theorem** (lines 145–147) & proof constructions (lines 179–232) | `sorgenfreyAntiDiagCover`, `sorgenfreyShrinking_zero_eq`, `sorgenfreyShrinking_succ_inter_antiDiagonal`, `sorgenfreyBoxRadiusSet`, `sorgenfreyBoxRadiusSet_mono`, `subset_iUnion_sorgenfreyBoxRadiusSet`, `exists_nested_intervals_dense_inter`, `coverOrder_eq_succ_of_open_shrinking_sorgenfreyAntiDiagCover`, `not_coveringDim_le_sorgenfreyPlane`, `coveringDim_sorgenfreyPlane` | `SorgenfreyProperties`, `SorgenfreyPlaneDim` | Shows $\mathrm{ord}\,\mathscr{V} = n + 1$ for every open shrinking $\mathscr{V}$ of $\mathscr{U}$ |
| **Remark\***: Niemytzki plane (lines 234–236) | `NiemytzkiPlane`, `NiemytzkiPlane.instTopologicalSpace`, `NiemytzkiPlane.instT2Space`, `NiemytzkiPlane.isClosed_subset_boundaryLine`, `niemytzkiCover`, `niemytzkiDiskRadiusSet`, `not_coverOrder_le_of_open_shrinking_niemytzkiCover`, `not_coveringDim_le_niemytzkiPlane`, `coveringDim_niemytzkiPlane` | `NiemytzkiPlane` | Chord witness $(\frac{a+b}{2}, \frac{1}{k+1})$ in all $V_{j+1}$ |
| Discrepancy counterexamples (lines 181–183, 200) | `exists_two_disjoint_bernstein_sets_compl_not_bernstein`, `not_sorgenfreyBoxRadiusSet_antitone` | `ErrataCounterexamples` | See `## Formalization Notes` |
