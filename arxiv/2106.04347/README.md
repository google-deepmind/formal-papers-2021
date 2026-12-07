# Formalization of *Quasi-Stirling Polynomials on Multisets* (`arXiv:2106.04347`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `multis.tex` (`arXiv:2106.04347`).

### 1. Omitted Distinctness Condition $\pi_i \ne \pi_j$ in the Prose Definition of Quasi-Stirling Permutations

- **Location**: `multis.tex`, Abstract (line 79) and Section 1 (line 128).
- **Verbatim source text**:
  > A permutation $\pi$ of a multiset is said to be a *quasi-Stirling* permutation if there does not
  > exist four indices $i < j < k < \ell$ such that $\pi_i = \pi_k$ and $\pi_j = \pi_\ell$.
- **Note**: On a multiset containing an element with multiplicity at least $4$, omitting the
  intended condition $\pi_i \ne \pi_j$ (i.e., $1212$-pattern avoidance, requiring two distinct
  interleaved values) rules out any permutation in which a single value occurs at least four times.
  For $\mathcal{M} = \{1^4\}$ ($n = 1$, $k_1 = 4$, $K = 4$):
  1. Under the literal prose wording (`IsNaiveQuasiStirlingWord` in
     `Papers/arxiv_2106_04347/Defs.lean`), the unique permutation $\pi = 1111$ has indices
     $0 < 1 < 2 < 3$ with $\pi_0 = \pi_2 = 1$ and $\pi_1 = \pi_3 = 1$, so the naive set of
     quasi-Stirling permutations is empty (`not_isNaiveQuasiStirlingWord_replicate_four`) and its
     naive quasi-Stirling polynomial vanishes identically.
  2. This contradicts the claim on `multis.tex` line 174 ("for any multiset $\mathcal{M} =
     \{1^k, 2, 3, \dots, n\}$ with $k \ge 1$, the quasi-Stirling permutations of $\mathcal{M}$ are
     equivalent to Stirling permutations of $\mathcal{M}$"), Corollary 1.3 (`coro1`, which gives
     $Q_{\{1^4\}}(t) = t$), and Theorem 1.2 (`mainth1`, whose left-hand side for $n = 1, K = 4$
     has linear coefficient $\frac{1}{4}\binom{4}{1} = 1 \ne 0$).
- **Counterexample and resolution**:
  - `not_isNaiveQuasiStirlingWord_replicate_four` (`Papers/arxiv_2106_04347/Defs.lean`):
    `¬ IsNaiveQuasiStirlingWord ([1, 1, 1, 1] : List ℕ)`.
  - `naiveQuasiStirlingPoly_replicate_four_ne_stirlingPoly`
    (`Papers/arxiv_2106_04347/MainTheorems.lean`): shows that for
    $\mathcal{M} = \{1^4\}$, `naiveQuasiStirlingPoly ℚ` differs from
    `(reducedStirlingMultiset 1 4).stirlingPoly ℚ = X`.
  - `naiveQuasiStirlingPoly_replicate_four_gf_ne` (`Papers/arxiv_2106_04347/MainTheorems.lean`):
    shows that Theorem 1.2 (`(\ref{eqmain})`) fails on $\mathcal{M} = \{1^4\}$ under
    `naiveQuasiStirlingPoly`.
  - **Formalization**: Formalize `IsQuasiStirlingWord` (`Papers/arxiv_2106_04347/Defs.lean`) as
    $\forall i < j < k < \ell,\; \pi_i = \pi_k \to \pi_j = \pi_\ell \to \pi_i = \pi_j$
    (equivalently excluding $i < j < k < \ell$ with $\pi_i = \pi_k \ne \pi_j = \pi_\ell$), matching
    Archer–Gregory–Pennington–Slayden and all results in `multis.tex`.

### 2. Strict Inequality $\pi_j > \pi_i$ in the Definition of Multiset Stirling Permutations

- **Location**: `multis.tex`, Section 1 (line 99).
- **Verbatim source text**:
  > A permutation $\pi$ of a multiset $\mathcal{M}$ is said to be a *Stirling* permutation if
  > $i < j < k$ and $\pi_i = \pi_k$, then $\pi_j > \pi_i$.
- **Note**: For multisets $\mathcal{M} = \{1^2, 2^2, \dots, n^2\}$ (Gessel–Stanley), every
  element has multiplicity $2$, so strict ($\pi_j > \pi_i$) and weak ($\pi_j \ge \pi_i$)
  inequalities coincide. On general multisets with an element occurring at least $3$ times,
  however, Brenti's definition requires the weak inequality $\pi_j \ge \pi_i$. Under literal
  strict inequality $\pi_j > \pi_i$ (`IsNaiveStirlingWord` in
  `Papers/arxiv_2106_04347/Defs.lean`):
  1. Every permutation of a multiset containing some value with multiplicity at least $3$ fails
     the strict condition at three occurrences $i < j < k$ of that value, so the naive Stirling
     permutation set is empty (`not_isNaiveStirlingWord_of_three_le_count`).
  2. For $\mathcal{M} = \{1^3\}$ ($n = 1$, $k_1 = 3$), $[1, 1, 1] \in \overline{\mathcal{Q}}_{\{1^3\}}$
     while the naive Stirling set is empty, contradicting `multis.tex` line 174.
  3. For $\mathcal{M} = \{1^2, 2^2\}$ ($n = 2$, $k_1 = k_2 = 2$, $K = 4$), the reduced multiset
     $\mathcal{M}' = \{1^{K-n+1}, 2\} = \{1^3, 2\}$ has multiplicity $3$ at $1$, so the naive
     Stirling polynomial $Q^{\mathrm{naive}}_{\mathcal{M}'}(t) = 0 \ne \overline{Q}_{\mathcal{M}}(t)$,
     contradicting Corollary 1.3 (`coro1`, `multis.tex` lines 176–179).
- **Counterexample and resolution**:
  - `not_isNaiveStirlingWord_replicate_three` (`Papers/arxiv_2106_04347/Defs.lean`):
    `¬ IsNaiveStirlingWord ([1, 1, 1] : List ℕ)`.
  - `quasiStirlingPerms_replicate_three_ne_naive` (`Papers/arxiv_2106_04347/MainTheorems.lean`):
    shows `quasiStirlingPerms {1^3} ≠ naiveStirlingPerms {1^3}`, giving a counterexample to `multis.tex` line 174.
  - `quasiStirlingPoly_pair_two_ne_naiveStirlingPoly_reduced`
    (`Papers/arxiv_2106_04347/MainTheorems.lean`): shows
    `quasiStirlingPoly ℚ {1^2, 2^2} ≠ naiveStirlingPoly ℚ (reducedStirlingMultiset 2 4)`,
    refuting Corollary 1.3 (`coro1`) under the literal strict inequality.
  - **Formalization**: Formalize Stirling permutations via `List.IsStirlingWord`
    (`PaperLib/Combinatorics/Enumerative/StirlingPermutation.lean`) using the standard weak
    inequality $\pi_i \le \pi_j$ for $i < j < k$ with $\pi_i = \pi_k$, matching Brenti's
    multiset Stirling permutations and all results in Section 1 of `multis.tex`.

## Source & Attribution

- **Title**: *Quasi-Stirling Polynomials on Multisets*
- **Author(s)**: Sherry H. F. Yan, Xue Zhu
- **Copyright**: Copyright © 2022 Sherry H. F. Yan, Xue Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04347 (`arXiv:2106.04347v1`); DOI: https://doi.org/10.1016/j.aam.2022.102415; Advances in Applied Mathematics (Rank #207)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate constructions, bijections, enumerative identities, real-rootedness
theorems, and concrete figure witnesses in `multis.tex` are
formalized in `Papers.arxiv_2106_04347` and proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no extra axioms, and no
megatheorems.

Notes on scope and conventions:
- **Standing multiset convention**: Throughout `multis.tex`, a multiset
  $\mathcal{M} = \{1^{k_1}, 2^{k_2}, \dots, n^{k_n}\}$ with $k_i \ge 1$ has positive length $n \ge 1$
  (`hn : 1 ≤ n`, `hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i`) in Theorem 1.2, Corollary 1.3, Lemma 2.5,
  Theorem 2.3, and Lemma 2.6. For Corollary 1.4 (real-rootedness), Corollary 1.5 (log-concavity and
  unimodality), and the arbitrary-multiset order-isomorphism bridge, the formalization proves the
  statements for every finite multiset `M : Multiset α` over any `[LinearOrder α]`, including `M = 0`
  (where $\overline{Q}_\emptyset(t) = t$).
- **Prose definition formalization notes**:
  1. In `multis.tex` lines 79 and 128, the prose definition of a quasi-Stirling permutation omits
     $\pi_i \ne \pi_j$; the formalization uses the intended $1212$-avoidance condition
     (`IsQuasiStirlingWord`) and proves counterexamples on $\mathcal{M} = \{1^4\}$ in `## Formalization Notes`.
  2. In `multis.tex` line 99, the definition of a multiset Stirling permutation writes $\pi_j > \pi_i$
     rather than Brenti's weak inequality $\pi_j \ge \pi_i$; the formalization uses the intended
     weak inequality (`List.IsStirlingWord`) and proves counterexamples on $\mathcal{M} = \{1^3\}$
     and $\mathcal{M} = \{1^2, 2^2\}$ ($\mathcal{M}' = \{1^3, 2\}$) in `## Formalization Notes`.

## Module Inventory

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| `Papers.arxiv-2106.04347.Defs` | `multisetOfMultiplicity`, `reducedStirlingMultiset`, `IsQuasiStirlingWord`, `quasiStirlingPerms`, `quasiStirlingPoly`, `wordFirst`/`wordLast`, `treeFirst`/`treeLast`, `nodeCdes`/`treeCdes`, `TreeM`, `HalfEdgeTree`, `BlockTree`, `PruferPair`, `figureT` | Section 1 & Section 2 definitions, Figure `T` |
| `Papers.arxiv-2106.04347.TreeBijection` | Forward/inverse recursive maps `phiTree`/`invPhiTree`, `phiEquiv`, descent and endpoint preservation, `quasiStirlingPoly_eq_sum_treeM`, `phiTree_figureT` | Theorem 2.1 (`thphi`), eq `(tree)`, Figure `T` example |
| `Papers.arxiv-2106.04347.HalfEdgeTrees` | `isTreeM_stripHalfEdges`, `evenSlotCount`, `isForcedSlot`, `card_isForcedSlot_eq_nodeCdes`, `card_halfEdgeTree_eq_sum_treeM`, `gf_halfEdgeTree_eq_sum_treeM` | Section 2 half-edge trees and `(1 - t)^{K+1}` generating-function bridge |
| `Papers.arxiv-2106.04347.HalfEdgeBijection` | Compartment/block maps `psiTree`/`invPsiTree`, `psiEquiv`, concrete witness `figurePsiBT`/`figurePsiHET` | Theorem 2.2 (`thpsi`), Figure `psi` (`11.pdf`) |
| `Papers.arxiv-2106.04347.PruferPairs` | Binomial identity `sum_Icc_mul_choose_pred_eq`, `card_pruferPair_eq_div`, greedy peeling equivalence between `ValidTreeCode` and `PruferPair` | Lemma 2.4 (`lemiden`), Lemma 2.5 (`lemP`) |
| `Papers.arxiv-2106.04347.PruferBijection` | Tree extraction/assembly `thetaEquiv`, `card_blockTree_eq_div`, concrete witness `figureThetaTree`/`figureThetaPrufer` | Lemma 2.6 (`lemtheta`), Theorem 2.3 (`thBT`, `eqBT`), Figure `theta` (`22.pdf`) |
| `Papers.arxiv-2106.04347.MainTheorems` | `card_halfEdgeTree_eq_div`, `quasiStirlingPoly_eq_one_sub_pow_mul_gf`, `gf_eq_quasiStirlingPoly_mul_inv`, `elizalde_pair_gf_mul_eq`, `eulerian_quasiStirling_gf_mul_eq`, `quasiStirlingPoly_eq_reducedStirlingPoly`, `exists_hasSimpleNegRoots_quasiStirlingPoly`, `isNonposRealRooted_quasiStirlingPoly`, `hasUltraLogConcaveCoeffsAt_quasiStirlingPoly`, `hasLogConcaveCoeffsAt_quasiStirlingPoly`, `isUnimodalFin_quasiStirlingPoly`, `card_quasiStirlingPerms_stirlingDes_eq`, `conjecture_archer_gregory_pennington_slayden`, `card_quasiStirlingPerms_pair_eq_factorial_mul_catalan`, `joint_witness_1223`, naive-word counterexamples | Eq `(eqT*)`, Theorem 1.2 (`mainth1`), eq `(eq3)`, Eulerian identity, Corollaries 1.3–1.5, Conjecture 1.1 |

## Upstream Reusable Components (`PaperLib`)

The formalization reuses `PaperLib.Combinatorics.RecursiveTree.OrderedTree` and
`PaperLib.Combinatorics.Derangements.EulerianSeries`, and builds upon three reusable
`PaperLib` leaves proved under standard Lean axioms:
- `PaperLib.Analysis.Interlacing.EulerianStep`: Branden interlacing, `HasSimpleNegRoots`,
  `IsNonposRealRooted`, ultra-log-concavity, log-concavity, unimodality, and Hirzebruch
  Eulerian-step real-rootedness.
- `PaperLib.Combinatorics.Enumerative.StirlingPermutation`: multiset permutations, Stirling
  permutations and polynomials, `stirlingInsertMaxEquiv`, and the derivative recurrence for
  `Multiset.stirlingPoly`.
- `PaperLib.Combinatorics.Enumerative.StirlingRealRoots`: Brenti's real-rootedness theorem for
  arbitrary multiset Stirling polynomials and its log-concavity/unimodality consequences.
