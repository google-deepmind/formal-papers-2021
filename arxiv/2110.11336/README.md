# A Constructive Proof of the Bollobás–Varopoulos Theorem (`arXiv:2110.11336v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dylanger S. Pittman, *"A constructive proof of the Bollobás-Varopoulos
theorem"* (`arXiv:2110.11336v2`, 2021-10-19).

## Formalization Notes

All numbered theorem and corollary statements in Dylanger S. Pittman, *"A constructive proof of the
Bollobás-Varopoulos theorem"* (`arXiv:2110.11336v2`, `Boll-Vara.tex` — Theorem 1.1 and
Corollaries 2.1–2.5) hold as stated and are proved in Lean without adding extra hypotheses beyond
measurable-set membership for sets evaluated under $\nu$.

Two intermediate steps inside Section 3's proof of Theorem 1.1 (`Boll-Vara.tex`, lines 184–281)
require adjustment during formalization:

### 1. Venn-diagram minterm formula (`Boll-Vara.tex`, lines 186–196, `arXiv:2110.11336v2`)

- **Compiled source passage**: For a nonempty subset $Q \subseteq [n]$, line 186 defines
  $$S_Q = \left(\bigcap_{i \in Q} A_i\right) \setminus \left(\bigcap_{i \notin Q} A_i\right),$$
  and lines 188–196 state that $S_Q \cap S_P = \varnothing$ whenever $Q \neq P$ and
  $A_k = \bigcup_{Q \ni k} S_Q$.
- **Note**: Subtracting the intersection $\bigcap_{i \notin Q} A_i$ rather than the union
  $\bigcup_{i \notin Q} A_i$ allows elements belonging to $\bigcap_{i \in P} A_i$ (for a larger
  index set $P \supsetneq Q$) to remain in $S_Q$ whenever at least one $j \notin P$ misses those
  elements, so $S_Q$ and $S_P$ need not be disjoint for $n \ge 3$ (and for $Q = [n]$, the empty
  intersection $\bigcap_{i \in \varnothing} A_i = \Omega$ makes $S_{[n]}$ empty).
- **Lean counterexample**: `Papers.arxiv_2110_11336.not_disjoint_rawVennAtom_example` in
  `Papers/arxiv_2110_11336/BollobasVaropoulos.lean` instantiates
  $(\Omega, \nu) = (\mathbb{R}, \lambda|_{[0, 3]})$, $A = [0, 3]$,
  $(A_0, A_1, A_2) = ([0, 2], [0, 2], [2, 3])$, and $m = (1, 1, 1)$, verifying every hypothesis of
  Theorem 1.1 (including the Hall sum inequality on all subsets of $\mathrm{Fin}\,3$) and showing
  that for the distinct nonempty subsets $Q = \{0\}$ and $P = \{0, 1\}$,
  `rawVennAtom S {0}` and `rawVennAtom S {0, 1}` both contain $[0, 2)$ and intersect in a set of
  measure $2 > 0$.
- **Formalized statement**: `Papers.arxiv_2110_11336.vennAtom` defines
  $$S_Q = \left(\bigcap_{i \in Q} A_i\right) \setminus \left(\bigcup_{i \notin Q} A_i\right),$$
  for which pairwise disjointness (`disjoint_vennAtom`) and the exact union decompositions
  (`eq_biUnion_vennAtom`, `biUnion_eq_biUnion_vennAtom`, `iUnion_eq_biUnion_vennAtom`) hold.

### 2. Passage from dyadic $\xi$-approximations to the limit (`Boll-Vara.tex`, lines 258–263, `arXiv:2110.11336v2`)

- **Compiled source passage**: Setting $\xi_i = \xi / 2^i$ for $i \in \mathbb{N} \cup \{0\}$,
  lines 258–263 observe that the numerical demands $\xi_i d_{k, \xi_i}$ are monotonically
  increasing in $i$ and invoke Corollary 2.1 to assert the existence of nested
  measurable families $B_{k, \xi_0} \subseteq B_{k, \xi_1} \subseteq \cdots \subseteq A_k$
  satisfying $\nu(B_{k, \xi_i}) = \xi_i d_{k, \xi_i}$ and $B_{k, \xi_i} \cap B_{k', \xi_i} =
  \varnothing$ for $k \neq k'$.
- **Note**: Corollary 2.1 produces subsets of prescribed smaller measure inside a single
  measurable set, whereas Corollary 2.5 produces disjoint approximations
  independently at each scale $\xi_i$. A valid disjoint choice at scale $\xi_0$ can place mass of
  $B_{1, \xi_0}$ inside an overlap region $A_1 \cap A_2$ where $A_2$ has tight slack, leaving too
  little room in $A_2 \setminus B_{1, \xi_0}$ to accommodate the larger demand $\xi_i d_{2, \xi_i}$
  at finer scales while keeping $B_{1, \xi_0} \subseteq B_{1, \xi_i}$ and
  $B_{1, \xi_i} \cap B_{2, \xi_i} = \varnothing$.
- **Lean counterexample**: `Papers.arxiv_2110_11336.not_exists_nested_disjoint_dyadic_extension_example`
  in `Papers/arxiv_2110_11336/BollobasVaropoulos.lean` instantiates
  $(\Omega, \nu) = (\mathbb{R}, \lambda|_{[0, 3]})$, $A = [0, 3]$,
  $(A_0, A_1) = ([0, 2], [0, 1])$, $m = (1, 1)$, and $\xi = 1 / 100 \le m_k / (2^{2+1} + 1)$,
  exhibits a valid level-$0$ disjoint pair
  $B_0 = ([0, 5/100] \cup (1, 187/100],\, (5/100, 97/100])$ of exact measures
  $\xi d_{k, \xi} = 92/100$, and proves that no nested disjoint sequence $(B_i)_{i \ge 0}$
  extending $B_0$ can achieve the required measures $\xi_i d_{k, \xi_i}$ (since at $i = 2$,
  $B_{2, 1} \subseteq (5/100, 1]$ forces $\nu(B_{2, 1}) \le 95/100 < 98/100 = \xi_2 d_{1, \xi_2}$).
- **Amended proof step**: In `Papers.arxiv_2110_11336.bollobas_varopoulos`, the dyadic
  $\xi_r$-approximations from `exists_disjoint_measurableSet_subset_measureReal_eq_mul_shiftedDemand`
  induce Venn-atom mass vectors $x^{(r)}_{k, Q} = \nu(B_{k, \xi_r} \cap S_Q)$ in the compact cube
  $\prod_{k, Q} [0, \nu(S_Q)]$. Sequential compactness extracts a convergent subsequence whose
  limit masses satisfy $\sum_{k \in Q} x^*_{k, Q} \le \nu(S_Q)$ and
  $\sum_{Q \ni k} x^*_{k, Q} = m_k$, after which Corollaries 2.1 and 2.2 partition each Venn atom
  $S_Q$ once to construct pairwise disjoint measurable subsets $B_k \subseteq A_k$ of exact measure
  $m_k$.

## Source & Attribution

- **Title**: *A constructive proof of the Bollobás-Varopoulos theorem*
- **Author(s)**: Dylanger S. Pittman
- **Copyright**: Copyright © 2021 Dylanger S. Pittman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11336 (`arXiv:2110.11336v2`, submitted 2021-10-19); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem and corollary in the preprint (Theorem 1.1 and Corollaries 2.1–2.5) is formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorem or conditional conjecture assumptions.

On an arbitrary measurable space $(\Omega, \Sigma)$ equipped with a finite atomless measure $\nu$
(`MeasureTheory.IsFiniteMeasure ν`, `MeasureTheory.IsAtomless ν`), given measurable sets
$S_1, \dots, S_n$ and positive real demands $m_1, \dots, m_n > 0$, there exist pairwise disjoint
measurable subsets $B_k \subseteq S_k$ with $\nu(B_k) = m_k$ for all $k \in \{1, \dots, n\}$ if and
only if
$$\nu\left(\bigcup_{i \in I} S_i\right) \ge \sum_{i \in I} m_i \qquad \text{for every } I \subseteq \{1, \dots, n\}.$$

In addition to the positive-demand theorem on finite atomless measure spaces
(`Papers.arxiv_2110_11336.bollobas_varopoulos`), the formalization includes the extension to
nonnegative demands $m_k \ge 0$
(`Papers.arxiv_2110_11336.exists_disjoint_measurableSet_subset_measureReal_eq_iff`) and the
localization to measurable subsets $S_i \subseteq A$ of a finite-measure measurable set $A$ under
an arbitrary (possibly infinite) atomless measure $\nu$
(`Papers.arxiv_2110_11336.bollobas_varopoulos_of_subset_lt_top`).

All theorem and corollary statements hold as stated in `arXiv:2110.11336v2`. Two intermediate
steps in Section 3's proof (the subtracted term in the Venn-diagram minterm formula and the passage
from dyadic $\xi$-approximations to the limit) are adjusted as documented in `## Formalization Notes`.

## Module Structure and Source Correspondence

All paper-specific declarations live in `namespace Papers.arxiv_2110_11336` and are exported via
`Papers/arxiv_2110_11336.lean`.

| Paper section (`Boll-Vara.tex`) | Lean module | Main declarations (`Papers.arxiv_2110_11336`) |
|:--- |:--- |:--- |
| Section 2.1, atom finiteness & non-atomic splitting (line 100) | `Papers/arxiv_2110_11336/Background.lean` | `measure_lt_top_of_isAtom`, `isAtomless_iff_measureReal_lt_lt` |
| Section 2.1, Corollary 2.1 | `Papers/arxiv_2110_11336/Background.lean` | `exists_measurableSet_subset_measureReal_eq` |
| Section 2.1, Corollary 2.2 | `Papers/arxiv_2110_11336/Background.lean` | `exists_disjoint_measurableSet_iUnion_measureReal_eq` |
| Section 2.2, Corollary 2.3 | `Papers/arxiv_2110_11336/Background.lean` | `exists_disjoint_subset_ncard_eq_iff` |
| Section 2.2, Corollary 2.4 | `Papers/arxiv_2110_11336/Background.lean` | `discreteWeightedMeasure`, `instIsFiniteMeasureDiscreteWeightedMeasure`, `discreteWeightedMeasure_real_apply`, `discreteWeightedMeasure_real_biUnion`, `exists_disjoint_subset_discreteWeightedMeasure_eq_iff` |
| Section 2.2, Corollary 2.5 | `Papers/arxiv_2110_11336/Background.lean` | `measureReal_biUnion_subcollection_eq`, `exists_disjoint_subcollection_measureReal_biUnion_eq_iff`, `exists_disjoint_measurableSet_subset_of_subcollection_hall` |
| Section 1, Theorem 1.1 & Section 3 | `Papers/arxiv_2110_11336/BollobasVaropoulos.lean` | `vennAtom`, `shiftedDemand`, `exists_disjoint_measurableSet_subset_measureReal_eq_mul_shiftedDemand`, `tendsto_dyadic_mul_shiftedDemand`, `bollobas_varopoulos`, `exists_disjoint_measurableSet_subset_measureReal_eq_iff`, `bollobas_varopoulos_of_subset_lt_top` |
| Benchmarks & Section 3 proof notes | `Papers/arxiv_2110_11336/BollobasVaropoulos.lean` | `exists_disjoint_subset_Icc_overlap_three`, `not_exists_disjoint_subset_Icc_overlap_three_infeasible`, `rawVennAtom`, `not_disjoint_rawVennAtom_example`, `not_exists_nested_disjoint_dyadic_extension_example` |
