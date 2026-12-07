# Vertex-Regular $1$-Factorizations in Infinite Graphs (`arXiv:2106.09468v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Simone Costa and Tommaso Traetta, *Vertex-regular $1$-factorizations in
infinite graphs* (`arXiv:2106.09468v1`). Every compiled definition, lemma, proposition, theorem,
and corollary of the source paper is proved across arbitrary universe levels under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero conditional `Prop` hypotheses.

## Formalization Notes

All mathematical theorem, proposition, lemma, and corollary statements in Simone Costa and Tommaso
Traetta, *Vertex-regular $1$-factorizations in infinite graphs* (`arXiv:2106.09468v1`,
`main.tex`) hold as stated and are formalized in full generality
under standard Lean axioms. Below we record three proof-step discrepancies encountered in the
compiled proofs of Lemma 4.1 and Theorem 5.2, each accompanied by a compiling counterexample on
genuine infinite-group carriers in `Papers/arxiv_2106_09468/ErrataCounterexamples.lean`.

### 1. Proof-Step Discrepancies (`arXiv:2106.09468v1`)

#### 1.1 Omitted identity element in the centralizer decomposition of Lemma 4.1 (`main.tex:353`)

- **Source text (`arXiv:2106.09468v1`, `main.tex:353-355`)**: For an infinite group $G$,
  $U = G \setminus (I(G) \cup \{0\})$, $x \in U$, and $J = C(x) \cap I(G)$, the proof states:
  "Since $C(g) = J \cup (C(g) \cap U)$, we have that $|C(g)| < |G|$" (where $g$ denotes $x$).
- **Note**: The group identity $0$ belongs to the centralizer $C(x)$, yet $0 \notin I(G)$
  (so $0 \notin J$) and $0 \notin U = G \setminus (I(G) \cup \{0\})$. Consequently,
  $0 \notin J \cup (C(x) \cap U)$, and the equality $C(x) = J \cup (C(x) \cap U)$ does not hold;
  instead $C(x) = J \cup (C(x) \cap U) \cup \{0\}$.
- **Counterexample & resolution**: Verified on $G = \mathbb{Z}$ (`Multiplicative ℤ`) with $x = 1$
  by `counterexample_centralizer_union_missing_one` in
  `Papers/arxiv_2106_09468/ErrataCounterexamples.lean`. Including the singleton $\{1_G\}$ gives
  $|C(x)| \le |J| + |C(x) \cap U| + 1 < |G|$ on every infinite group $G$, as formalized in
  `card_sdiff_involutionSet_singleton_one` (`Papers/arxiv_2106_09468/CompleteEquipartite.lean`).

#### 1.2 Swapped orders of $G_1$ and $L_1$ in Theorem 5.2 (`main.tex:512-513`)

- **Source text (`arXiv:2106.09468v1`, `main.tex:512-513, 528`)**: Given an $H$-regular
  $1$-factorization of $K_{m'}[n']$ identified with $\mathrm{Cay}[H : H \setminus K]$ where
  $|H| = m' n'$, $|K| = n'$, and $|H : K| = m'$, the proof chooses groups $G_1$ and $L_1$ of
  orders $|G_1| = n / n'$ and $|L_1| = m / m'$, sets $L = L_1 \times K$ inside
  $G = G_1 \times L_1 \times H$, and concludes that $\mathrm{Cay}[G : G \setminus L] = K_m[n]$.
- **Note**: With $L = \{0\} \times L_1 \times K \le G_1 \times L_1 \times H$, the subgroup
  order is $|L| = |L_1| \cdot |K| = (m / m') n'$ and the index is
  $|G : L| = |G_1| \cdot |H : K| = (n / n') m'$, producing $K_{(n/n')m'}[(m/m')n']$ instead of
  $K_m[n]$. For example, when $m' = 2, n' = 1, m = 2, n = \aleph_0$ and $H = \mathbb{Z}_2$ with
  $K = \{0\}$, setting $|G_1| = n / n' = \aleph_0$ and $|L_1| = m / m' = 1$ yields $|L| = 1$ and
  $|G : L| = \aleph_0$, so $\mathrm{Cay}[G : G \setminus L] \cong K_{\aleph_0}[1]$ rather than
  $K_2[\aleph_0]$.
- **Counterexample & resolution**: Verified by `counterexample_swapped_factor_orders_not_iso` in
  `Papers/arxiv_2106_09468/ErrataCounterexamples.lean`. Choosing $|G_1| = m / m'$ and
  $|L_1| = n / n'$ restores $|L| = (n / n') n' = n$ and $|G : L| = (m / m') m' = m$, as
  implemented in `exists_vertexRegular_subfactorization_completeEquipartite`
  (`Papers/arxiv_2106_09468/Subfactorizations.lean`).

#### 1.3 Disjointness from $L$ in the second non-involution case of Theorem 5.2 (`main.tex:523-525`)

- **Source text (`arXiv:2106.09468v1`, `main.tex:523-525`)**: When $G_1 \times L_1$ has no
  elements of order greater than $2$ and $U = H \setminus (I(H) \cup \{0\})$ is nonempty, the proof
  states that $((G_1 \times L_1) \setminus \{0\}) \times U$ consists of elements belonging to
  $G \setminus (H \cup L)$.
- **Note**: When $m = m'$ (so $|G_1| = m / m' = 1$ and $G_1$ is trivial), every non-identity
  element of $G_1 \times L_1$ has the form $(0, \ell_1)$ with $\ell_1 \in L_1 \setminus \{0\}$. If
  $u \in U \cap K$ (an element of $K$ of order $> 2$), then $((0, \ell_1), u)$ lies in
  $\{0\} \times L_1 \times K = L$, so $((G_1 \times L_1) \setminus \{0\}) \times U$ is not
  contained in $G \setminus (H \cup L)$. Concretely, for $m' = m = 2$, $n' = n = \aleph_0$,
  $H = D_\infty$ (`DihedralGroup 0`), $K = \langle r_1 \rangle$ (`dihedralRotSubgroup`),
  $G_1 = \{0\}$, and $L_1 = \bigoplus_{k \in \mathbb{N}} \mathbb{Z}_2$ (an infinite elementary
  abelian $2$-group of cardinality $n / n' = \aleph_0$), $G_1 \times L_1$ has no elements of order
  $> 2$, $r_1 \in U \cap K$, and $((0, \ell_1), r_1) \in L$ for every $\ell_1 \ne 0$.
- **Counterexample & resolution**: Verified by
  `counterexample_product_nonInvolutions_not_disjoint_L` in
  `Papers/arxiv_2106_09468/ErrataCounterexamples.lean`. Since $G_1$ and $L_1$ are chosen freely of
  cardinalities $m / m'$ and $n / n'$ (`main.tex:512`), taking `canonGroup κ` to include a free
  abelian factor whenever $\kappa \ge \aleph_0$ guarantees $|U(G_1)| = m$ when $m \ge \aleph_0$
  (giving $U(G_1) \times L_1 \times H \subseteq G \setminus (H \cup L)$) and $|U(L_1)| = n = |G|$
  when $m < \aleph_0 \le n$ (translating into $G \setminus (H \cup L)$ via a non-identity element
  of $G_1$ or a coset representative in $H \setminus K$ whenever $m > 1$, while $G \setminus L$ is
  empty when $m = 1$). Theorem 5.2 holds without any added hypotheses.

## Source & Attribution

- **Title**: *Vertex-regular $1$-factorizations in infinite graphs*
- **Author(s)**: Simone Costa, Tommaso Traetta
- **Copyright**: Copyright © 2021 Simone Costa, Tommaso Traetta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.09468 (`arXiv:2106.09468v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

- **Formalized arXiv version**: `arXiv:2106.09468v1` (`main.tex`).
- **Axiom footprint**: Verified strictly under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`); zero megatheorems or open-conjecture hypotheses are used.
- **Canonical carriers**: Stated directly on `SimpleGraph`, `SimpleGraph.mulCayley`,
  `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.IsCompleteMultipartite`,
  `SimpleGraph.IsKFactor`, `SimpleGraph.IsKFactorization`,
  `SimpleGraph.Embedding`, `DihedralGroup 0`, `FreeAbelianGroup`, and `Cardinal`. While the paper
  denotes general groups additively with right-translation Cayley adjacency `x - y ∈ S`, we use
  Mathlib's multiplicative `[Group G]` and `SimpleGraph.mulCayley S` (`u⁻¹ * v ∈ S`, invariant
  under left translations), which are canonically equivalent via group inversion.

## Module Structure & Source Correspondence

All declarations reside in `namespace Papers.arxiv_2106_09468` and are exported via
`Papers/arxiv_2106_09468.lean`:

| Module | Main Lean Declarations | Source Correspondence (`main.tex`) |
|:--- |:--- |:--- |
| `Defs.lean` | `IsConnectionSet`, `involutionSet`, `completeEquipartiteGraphCard`, `IsCompleteEquipartite`, `mulCayley_subgroup_compl_iso_completeEquipartite`, `graphAutGroup`, `factorizationAutGroup`, `IsVertexRegularGraph`, `IsGraphDecomposition`, `IsVertexRegularFamily`, `IsLeftRegularFamily`, `leftDiffSet`, `HasMultiplicityOneDiffs`, `CardinalDivides`, `cardinalQuot`, `IsSubfactorization`, `IsSubfactorization.exists_le` | Definitions & preliminary bridges in Sections 1, 2, 4, and 5 (`main.tex:97-208`, `main.tex:448-462`) |
| `Preliminaries.lean` | `sabidussi_theorem`, `cayley_of_vertexRegular_decomposition`, `isLeftRegular_decomposition_of_connectionSet_partition`, `exists_leftRegular_oneFactorization_of_subset_involutionSet`, `exists_vertexRegular_oneFactorization_of_subset_involutionSet`, `disjoint_leftDiffSet_involutionSet_of_hasMultiplicityOneDiffs`, `exists_leftRegular_oneFactorization_of_baseFactor`, `exists_vertexRegular_oneFactorization_of_baseFactor`, `wellFoundedLT_iff_nonempty_has_min`, `exists_wellOrder`, `exists_wellOrder_card_Iio_lt`, `transfinite_induction_min`, `transfinite_induction_with_min` | Theorem 2.1, Corollary 2.2, Proposition 2.3, Proposition 2.4, Definition 3.2 (`main.tex:234`), Theorem 3.3 (`main.tex:240`), Corollary 3.4, Theorem 3.5 |
| `CayleyOneFactorization.lean` | `exists_leftRegular_oneFactorization_of_no_involutions`, `exists_vertexRegular_oneFactorization_of_no_involutions`, `exists_leftRegular_oneFactorization_cayley`, `exists_vertexRegular_oneFactorization_cayley` | Theorem 3.1, Proposition 3.6 |
| `CompleteEquipartite.lean` | `card_sdiff_involutionSet_singleton_one`, `card_sdiff_involutionSet_subgroup`, `exists_leftRegular_iso_cayley_of_isVertexRegularFamily`, `exists_subgroup_of_completeEquipartite_iso_mulCayley`, `exists_vertexRegular_oneFactorization_completeEquipartite_iff`, `exists_vertexRegular_oneFactorization_completeGraph` | Lemma 4.1, Theorem 4.2, Theorem 1.1 (proved at `main.tex:421-437`), Corollary 4.3 (`main.tex:440`) |
| `ProductLift.lean` | `prodSectREmbedding`, `exists_prod_leftRegular_subfactorization`, `exists_prod_vertexRegular_subfactorization` | Lemma 5.1 |
| `Subfactorizations.lean` | `cardinalQuot_mul_eq`, `exists_vertexRegular_subfactorization_completeEquipartite`, `exists_vertexRegular_subfactorization_completeGraph_iff` | Theorem 5.2, Corollary 5.3 (`main.tex:534`) |
| `Witnesses.lean` | `dihedralRotSubgroup`, `exists_dihedral_regular_oneFactorization_K2_aleph0`, `exists_subfactorization_K2_aleph0_to_Kaleph0_aleph0`, `exists_subfactorization_Kaleph0_to_Kcontinuum` | Concrete non-abelian (`DihedralGroup 0`) and uncountable (`2^{ℵ₀}`) instantiations of Theorems 1.1, 3.1, 4.2, 5.2 and Corollaries 4.3, 5.3 |
| `ErrataCounterexamples.lean` | `counterexample_centralizer_union_missing_one`, `counterexample_swapped_factor_orders_not_iso`, `counterexample_product_nonInvolutions_not_disjoint_L` | Counterexamples for the three proof-step discrepancies in Sections 4 and 5 (`main.tex:353`, `main.tex:512-525`); see `## Formalization Notes` |
