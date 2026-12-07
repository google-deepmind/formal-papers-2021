# Formalization of *Structural fixed-point theorems* (`arXiv:2104.04626v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Structural fixed-point theorems*
- **Author(s)**: Brian Rabern and Landon Rabern
- **Copyright**: Copyright © 2021 Brian Rabern and Landon Rabern (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2104.04626> (`arXiv:2104.04626v1`, publication date
  `2021-04-09`, `arXiv math.CO`; staged LaTeX source in
  `FixedPoint.tex` with metadata recorded in
  `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>, legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided
  without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2104_04626.lean`,
  `Papers/arxiv_2104_04626/*.lean`, `Papers/arxiv_2104_04626/README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating and verifying the
  definitions, lemmas, theorems, and mathematical claims of the preprint in Lean 4 (`v4.36.0`).
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes every compiled mathematical definition, lemma, theorem, and structural
  claim in Sections 1–3 of `FixedPoint.tex` (`lines 1–130`) inside
  `namespace Papers.arxiv_2104_04626`, including Yablo's infinite acyclic dangerous digraph
  (`Section 1`, `\cite{yablo93}`), assignment patches $\alpha^I$, coordinate independence, functions
  respecting a digraph $\mathfrak{R}(G)$, dangerous digraphs (`Definition 1`), the inverse-image
  description $\mathfrak{R}^{-1}(\mathfrak{F})$, spanning/induced/embedding subgraph monotonicity
  and forbidding-subgraph characterization, the finite directed-cycle characterization, `Lemma 1`
  (``), `Lemma 2` (``), `Theorem 3`
  (``), and the concluding ultrafilter generalization to arbitrary vertex
  sets $V$ (`line 126`), with zero `sorry`s and zero unproven conjecture hypotheses.
- **Formalization conventions**:
  - Binary truth-value assignments $2^V$ (with $2 = \{0, 1\}$, `line 80`) are modeled as
    `V → Fin 2` with the product topology of discrete two-point spaces, and directed graphs
    $G = (V, E)$ with $E \subseteq V^2$ (permitting self-loops) are modeled via the canonical
    `Digraph V` carrier from `PaperLib.Combinatorics.Digraph.Basic`.
  - Section 3 (`line 102`) defines a digraph $G$ to be *locally finite* when $|N^+(v)|$ is finite
    for every $v \in V(G)$, which corresponds literally to out-local finiteness
    `Digraph.IsOutLocallyFinite G` (`∀ v, (G.outNeighborSet v).Finite`).
  - On 0-indexed `ℕ`, the reciprocal first-difference ultrametric on $2^\omega = (\mathbb{N} \to
    \mathrm{Fin}\,2)$ (`line 100`) reuses `PiNat.invFirstDiffDist` (`0` on the diagonal and
    `((firstDiff x y : ℝ) + 1)⁻¹` off the diagonal) and `PiNat.invFirstDiffMetricSpace` from
    `PaperLib.Topology.Instances.SequenceMetric`, satisfying both `< 1 / (k + 1)` for all
    `k : ℕ` and `< 1 / k` for `1 ≤ k` whenever `f x` and `x` agree up to `k` (`line 123`). Both
    Section 3's metric proof on $V = \mathbb{N}$ (where $2^V = 2^\omega$) via `Lemma 2` and the
    general-$V$ ultrafilter-convergence proof (`line 126`, covering arbitrary vertex types
    `V : Type*`, including $V = \mathbb{N}$ and $V = (\mathbb{N} \to \mathrm{Fin}\,2)$) are
    formalized.

## Section-to-Module Mapping

| Module | Source section | Mathematical contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2104_04626.lean`](Papers/arxiv_2104_04626/) | Umbrella | Public re-export of all paper modules. |
| [`Dangerous.lean`](Papers/arxiv_2104_04626/Dangerous.lean) | Sections 1–2 (`lines 77–96`, `123`) | Assignment patches `assignPatch`, coordinate independence `IsIndepOf`, digraph-respecting maps `Respects` and `respectingSet`, `Definition 1` (`IsDangerous`), inverse-image identity $\mathfrak{R}^{-1}(\mathfrak{F})$, spanning/induced/embedding subgraph monotonicity, directed-cycle dangerousness, finite-subset partial fixed points and finite characterization, Yablo's infinite acyclic dangerous digraph `yabloDigraph`, and finite non-degenerate witnesses. |
| [`CantorMetric.lean`](Papers/arxiv_2104_04626/CantorMetric.lean) | Section 3 (`lines 100`, `110–115`, `123`) | `Lemma 2` (`exists_fixedPt_of_forall_pos_exists_dist_lt`) with non-trivial contraction witness `halfContractWitness` and non-compact/discontinuous sharpness counterexamples, Tychonoff compactness of $\mathbb{N} \to \mathrm{Fin}\,2$, and prefix-approximation fixed-point criterion reusing `PiNat.invFirstDiffDist` and `PiNat.invFirstDiffMetricSpace`. |
| [`LocallyFinite.lean`](Papers/arxiv_2104_04626/LocallyFinite.lean) | Section 3 (`lines 97–127`) | `Lemma 1` (`forall_continuous_respectingSet_iff_isOutLocallyFinite`) and infinite inward-star sharpness witness `inStarNatDigraph`, `Theorem 3` via the Cantor ultrametric and `Lemma 2` on `Digraph ℕ`, `Theorem 3` on arbitrary vertex types `V : Type*` via ultrafilter convergence (`line 126`), and infinite separating witnesses. |

## Source Correspondence Table

All declarations below reside in `namespace Papers.arxiv_2104_04626`:

| Source item (`FixedPoint.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1 (`line 78`, `\cite{yablo93}`) | `yabloDigraph`, `yabloDigraph_ne_bot`, `isAcyclic_yabloDigraph`, `not_isOutLocallyFinite_yabloDigraph`, `isDangerous_yabloDigraph` | Yablo's infinite acyclic dangerous digraph on $\mathbb{N}$. |
| Section 2 (`lines 84–90`) | `assignPatch`, `IsIndepOf`, `isIndepOf_iff_const_on_assignPatch`, `coordFun`, `Respects`, `respectingSet` | Patches $\alpha^I$, coordinate independence, and $\mathfrak{R}(G)$ on arbitrary `V : Type*`. |
| Section 2, Definition 1 (`lines 91–93`) | `IsDangerous`, `isDangerous_iff_exists_fixedPoints_eq_empty` | Dangerous digraphs via fixed-point-free maps in $\mathfrak{R}(G)$. |
| Section 2 (`lines 95–96`) | `respectsInv`, `fixedPointFreeSet`, `respectsInvImage`, `respectsInvImage_fixedPointFreeSet`, `isDangerous_mono`, `isDangerous_of_induce`, `isDangerous_of_embedding`, `isDangerous_of_hom_injective`, `compl_respectsInvImage_fixedPointFreeSet_eq_forbidding`, `isDangerous_iff_exists_isDirectedCycle_of_finite`, `compl_isDangerous_eq_isAcyclic_of_finite`, `compl_respectsInvImage_fixedPointFreeSet_eq_no_directedCycle_of_finite` | $\mathfrak{R}^{-1}(\mathfrak{F})$ characterization, subgraph monotonicity, forbidding-subgraph characterization, and finite directed-cycle classification. |
| Section 3 (`line 100`) | `compactSpace_nat_fin_two`, `invFirstDiffDist_lt_one_div_add_one_of_forall_le`, `invFirstDiffDist_lt_one_div_of_forall_le`, `exists_fixedPt_of_forall_exists_forall_le_eq` | Tychonoff compactness of $2^\omega$ and prefix-agreement bounds via `PiNat.invFirstDiffMetricSpace`. |
| Section 3, Lemma 1 (``, `lines 104–106`) | `continuous_of_isOutLocallyFinite_of_respects`, `isOutLocallyFinite_of_forall_continuous_respectingSet`, `forall_continuous_respectingSet_iff_isOutLocallyFinite`, `forall_continuous_respectingSet_iff_isOutLocallyFinite_nat`, `forall_continuous_respectingSet_iff_isOutLocallyFinite_cantor` | Proved on arbitrary `V : Type*` (and specialized to `ℕ` and `ℕ → Fin 2`) for the product topology on `V → Fin 2`; paired with `inStarNatDigraph`. |
| Section 3, Lemma 2 (``, `lines 110–115`) | `exists_fixedPt_of_forall_pos_exists_dist_lt`, `exists_isFixedPt_of_forall_pos_exists_dist_lt`, `nonempty_fixedPoints_of_forall_pos_exists_dist_lt`, `exists_nontrivial_compact_metric_approx_fixedPt_witness` | Compact metric approximate fixed-point theorem with non-trivial contraction witness `halfContractWitness` and sharpness witnesses `noncompactApproxFixedWitness` and `discontinuousApproxFixedWitness`. |
| Section 3, Theorem 3 (``, `lines 119–126`) | `isDangerous_iff_exists_isDirectedCycle_nat_of_isOutLocallyFinite`, `isDangerous_iff_not_isAcyclic_of_isOutLocallyFinite`, `isDangerous_iff_exists_isDirectedCycle_of_isOutLocallyFinite`, `isDangerous_iff_exists_isCycle_of_isOutLocallyFinite`, `isDangerous_iff_exists_isDirectedCycle_cantor_of_isOutLocallyFinite`, `locallyFinite_dangerous_dichotomy_witnesses` | Proved both on `Digraph ℕ` via `PiNat.invFirstDiffMetricSpace` and `Lemma 2` (`lines 123–124`) and on arbitrary `V : Type*` via ultrafilter convergence (`line 126`). |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2104_04626'
```
