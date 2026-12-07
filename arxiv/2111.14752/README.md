# On $\star$-metric spaces (`arXiv:2111.14752v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, constructions, propositions, lemmas, theorems, and
corollaries in Shi-yao He, Li-Hong Xie, and Peng-Fei Yan, *On $\star$-metric spaces*
(`arXiv:2111.14752v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified during the formalization of Shi-yao He,
Li-Hong Xie, and Peng-Fei Yan, *On $\star$-metric spaces* (`arXiv:2111.14752v1`).

### 1. Converse Direction of Lemma 2.2 (`main.tex`, Section 2, line 182)

- **Compiled source statement (`arXiv:2111.14752v1`, Section 2, Lemma 2.2)**:
  > Let $(X, \Phi)$ be a uniform space. Then the set with the topology $\mathscr{T}_{\Phi}$ induced
  > by $\Phi$ is metrizable if and only if there is a base of the uniformity consisting of
  > countably many covers.
- **Note**:
  The equivalence holds when *$(X, \Phi)$ as a uniform space* is metrizable (i.e., when $\Phi$ is
  compatible with a metric uniformity), as in the cited reference (G. S. Gao, *Topological Space
  Theory*, Theorem 4.5.9). When weakened to metrizability of the *induced topological space*
  $(X, \mathscr{T}_\Phi)$, only the sufficiency direction ("if $\Phi$ admits a countable basis of
  covers, then $(X, \mathscr{T}_\Phi)$ is metrizable") holds in general; the necessity direction
  fails because distinct cover uniformities can induce the same metrizable topology without all of
  them admitting a countable basis.
- **Counterexample**:
  Equip $X = \mathbb{R}$ with the fine cover uniformity $\Phi_{\mathrm{fine}}$ consisting of all
  covers of $\mathbb{R}$ refined by an open cover of $\mathbb{R}$ in the Euclidean topology.
  Because $\mathbb{R}$ is metric (hence paracompact), $\Phi_{\mathrm{fine}}$ satisfies all cover
  uniformity axioms (U1)–(U4), and its induced topology $\mathscr{T}_{\Phi_{\mathrm{fine}}}$ is the
  standard Euclidean topology on $\mathbb{R}$, which is metrizable (`TopologicalSpace.MetrizableSpace ℝ`).
  However, $\Phi_{\mathrm{fine}}$ admits no countable basis of covers: given any sequence
  $(\mathscr{U}_n)_{n \in \mathbb{N}}$ in $\Phi_{\mathrm{fine}}$, for each $n \in \mathbb{N}$ one
  may choose $U_n \in \mathscr{U}_n$ and $r_n \in (0, 1/4)$ such that
  $B(n, 2 r_n) \subseteq U_n$; then the open cover
  $\mathscr{W} = \{ B(n, r_n) : n \in \mathbb{N} \} \cup \{ \mathbb{R} \setminus \mathbb{N} \} \in \Phi_{\mathrm{fine}}$
  cannot be refined by any $\mathscr{U}_n$.
- **Formalization resolution**:
  - The valid sufficiency direction—the sole direction invoked in the proof of Theorem 2.4—is
    formalized unconditionally in
    `UniformSpace.CoverUniformity.metrizableSpace_of_countable_basis`
    ([`PaperLib/Topology/UniformSpace/CoverUniformity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/UniformSpace/CoverUniformity.lean))
    and `Papers.arxiv_2111_14752.metrizableSpace_of_countable_cover_basis`
    ([`Papers/arxiv_2111_14752/Metrizability.lean`](Papers/arxiv_2111_14752/Metrizability.lean)).
  - The counterexample demonstrating that topological metrizability of $(X, \mathscr{T}_\Phi)$ does
    not imply existence of a countable cover basis for $\Phi$ is formalized in
    `Papers.arxiv_2111_14752.exists_metrizable_coverUniformity_without_countable_basis`
    ([`Papers/arxiv_2111_14752/Metrizability.lean`](Papers/arxiv_2111_14752/Metrizability.lean)).

## Source & Attribution

- **Title**: *On $\star$-metric spaces*
- **Author(s)**: Shi-yao He, Li-Hong Xie, Peng-Fei Yan
- **Copyright**: Copyright © 2021 Shi-yao He, Li-Hong Xie, Peng-Fei Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.14752 (`arXiv:2111.14752v1`); arXiv math.GN (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

A *$t$-definer* is a commutative, associative, monotone binary operation
$\star : [0, \infty) \times [0, \infty) \to [0, \infty)$ with neutral element $0$ that is
continuous in its first coordinate. A *$\star$-metric* on a type $X$ is a symmetric,
point-separating distance $d^\star : X \times X \to [0, \infty)$ satisfying the generalized
triangle inequality $d^\star(x, y) \le d^\star(x, z) \star d^\star(z, y)$.

All declarations in `Papers/arxiv_2111_14752/` reside in `namespace Papers.arxiv_2111_14752` and
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

### Reusable Topological Infrastructure

- [`PaperLib/Topology/UniformSpace/CoverUniformity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/UniformSpace/CoverUniformity.lean):
  Tukey–Weil cover uniformities (`UniformSpace.CoverUniformity`), stars, refinements and
  star-refinements, induced topologies, cover bases, and metrizability of countably based cover
  uniform spaces (`UniformSpace.CoverUniformity.metrizableSpace_of_countable_basis`).
- [`PaperLib/Topology/MetricSpace/StarMetric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/MetricSpace/StarMetric.lean):
  $t$-definers (`StarMetric.IsTDefiner`), standard examples (Łukasiewicz $\star_L$, maximum
  $\star_m$, and square-root $a \star b = (\sqrt{a} + \sqrt{b})^2$), $\star$-metric spaces
  (`StarMetric.IsStarMetric`), the non-metric example $d^\star(a, b) = (\sqrt{a} - \sqrt{b})^2$,
  open $\star$-balls, the induced topology $\mathscr{T}_{d^\star}$, and metrizability
  (`StarMetric.IsStarMetric.metrizableSpace`).

### Paper Modules (`Papers.arxiv_2111_14752`)

- [`Papers/arxiv_2111_14752.lean`](Papers/arxiv_2111_14752/): root export module.
- [`Papers/arxiv_2111_14752/Metrizability.lean`](Papers/arxiv_2111_14752/Metrizability.lean):
  - Definitions 1.1–1.2, Example 1.3 (`sqrtSq_isTDefiner_and_nonmetric_starMetric`), Remark 1.4
    (`lukasiewicz_is_metric`, `max_is_ultrametric`), and Theorem 1.5 (`t2Space_inducedTopology`,
    `firstCountableTopology_inducedTopology`, `normalSpace_inducedTopology`).
  - Lemma 2.2 (`metrizableSpace_of_countable_cover_basis` for the valid sufficiency direction, and
    `exists_metrizable_coverUniformity_without_countable_basis` demonstrating why the converse fails
    for general cover uniformities; see `## Formalization Notes`).
  - Lemma 2.3 (`exists_ball_star_subset`), Theorem 2.4 (`starMetric_metrizable`, answering
    Question 1.6 positively), Corollary 2.5 (`secondCountable_tfae`, 6-way equivalence), and
    Corollary 2.6 (`compact_tfae`, 7-way equivalence).
- [`Papers/arxiv_2111_14752/TotalBoundedness.lean`](Papers/arxiv_2111_14752/TotalBoundedness.lean):
  - Definition 3.1 (`IsEpsDense`, `IsTotallyBounded`), Theorem 3.2
    (`isTotallyBounded_of_omega_accumulation`), and Corollary 3.3
    (`isTotallyBounded_of_countablyCompactSpace`).
  - Subspace restriction (`subspaceDist`, `isStarMetric_subspaceDist`), Theorem 3.4
    (`IsTotallyBounded.subspace`), Theorem 3.5 (`isTotallyBounded_subspace_iff_closure`), and
    Corollary 3.6 (`isTotallyBounded_of_dense_subspace`).
  - Finite product $\star$-metrics $d_T^\star$ (`prodStarDist`) and $d_{\max}^\star$
    (`prodMaxDist`), product topology compatibility (`inducedTopology_prodStarDist_eq`,
    `inducedTopology_prodMaxDist_eq`), and Theorem 3.7 (`isTotallyBounded_prodStarDist_iff`,
    `isTotallyBounded_prodMaxDist_iff`).
  - Bounded truncation $\tilde{d}^\star = \min\{1, d^\star\}$ (`truncDist`, Proposition 3.8),
    disjoint union $\star$-metric $d_q^\star$ (`sigmaStarDist`, `inducedTopology_sigmaStarDist_eq`),
    and Theorem 3.9 (`isTotallyBounded_sigmaStarDist_iff`).
- [`Papers/arxiv_2111_14752/Completeness.lean`](Papers/arxiv_2111_14752/Completeness.lean):
  - Definition 4.1 (`StarConvergesTo`), Proposition 4.2
    (`tendsto_inducedTopology_iff_starConvergesTo`), Definition 4.3 (`IsStarCauchy`),
    Proposition 4.4 (`IsStarCauchy.starConvergesTo_of_mapClusterPt`), Definition 4.5
    (`IsStarComplete`), and Theorem 4.6 (`compactSpace_iff_isStarComplete_and_isTotallyBounded`).
  - Point-to-set distance (`infDist`), Proposition 4.7 (`closure_eq_setOf_infDist_eq_zero`),
    Definition 4.8 (diameter, `starDiam`), Theorem 4.9 (`isStarComplete_iff_cantor_intersection`,
    Cantor's intersection theorem), and Theorem 4.10 (`isStarComplete_iff_fip`, finite intersection
    property characterization).
  - Theorem 4.11 (`isStarComplete_subspace_iff_isClosed`), Theorem 4.12
    (`isStarComplete_prodStarDist_iff`, `isStarComplete_prodMaxDist_iff`), Theorem 4.13
    (`isStarComplete_sigmaStarDist_iff`), and Theorem 4.14 (`dense_iInter_of_isOpen_of_dense`,
    Baire category theorem for complete $\star$-metric spaces).

### Open Questions in the Preprint

The preprint poses two open questions: Question 1.6 (whether $(X, \mathscr{T}_{d^\star})$ is
always metrizable) is resolved positively by Theorem 2.4 (`starMetric_metrizable`), whereas
Question 4.15 (whether every $\star$-metric space embeds isometrically into a complete
$\star$-metric space) is left open as a research problem in the source text.
