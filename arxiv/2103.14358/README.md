# Formalization of arXiv:2103.14358v3 — *Exchange properties of finite set-systems*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Peter Frankl, János Pach, and Dömötör Pálvölgyi, *Exchange properties of finite set-systems* ([arXiv:2103.14358v3](https://arxiv.org/abs/2103.14358); journal version: *SIAM J. Discrete Math.* 36 (2022), no. 3, 1812–1823, [DOI: 10.1137/21m145149x](https://doi.org/10.1137/21m145149x))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv_2103_14358.lean` (all declarations strictly in `namespace Papers.arxiv_2103_14358`)
- **Upstream `PaperLib` prerequisites**:
  - `PaperLib.Combinatorics.Hypergraph.StrongIndep` (`TauCeti.UniformHypergraph.strongIndepNum`, Katona–Nemetz–Simonovits covering bounds)
  - `PaperLib.Combinatorics.Enumerative.BinomialAsymptotics` (`Real.sum_choose_mul_pow_le_exp_mul_div_pow`)
  - `PaperLib.Combinatorics.Matroid.Rank` (`Matroid.unif`, `Matroid.rk`, `Matroid.IsFlat`)
- **Verification Scope**: Every compiled definition, construction, lemma, claim, theorem (Theorems 1, 2, 3), Section 1 Remark (`HasEqualCardUnionExchange`), and Section 5 concluding remark in `main.tex` (`arXiv:2103.14358v3`) is formalized and proved with `0` `sorry`s under standard Lean axioms. (In the disjoint exchange conditions of Section 1, pairs $A, B \in \mathcal{F}$ are taken nonempty as in `main.tex:102` and `main.tex:499`, and `IsAtomicFamily.hasWeakExchange_iff_union_nonempty` / `IsAtomicFamily.hasSizeExchange_iff_union_nonempty` show equivalence with requiring only $(A \cup B)$ nonempty.)

## Source & Attribution

- **Title**: *Exchange properties of finite set-systems*
- **Author(s)**: Peter Frankl, János Pach, Dömötör Pálvölgyi
- **Copyright**: Copyright © 2021 Peter Frankl, János Pach, Dömötör Pálvölgyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14358 (`arXiv:2103.14358v3`); arXiv math.CO (2021, updated 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Set-System Foundations, Exchange Hierarchy & Pullbacks (`Basic.lean`)**:
   - Formalizes atomicity (`IsAtomicFamily`), set-system rank (`setSystemRank`), downward closure (`IsLowerSet`), AAK set-systems (`IsAAKSystem`), and the extremal function $f(n)$ (`aakMinCard`).
   - Formalizes all six disjoint exchange properties (`HasEqualCardUnionExchange` from the Section 1 Remark, `HasAAKExchange`, `HasWeakExchange`, `HasDirectedExchange`, `HasSizeExchange`, `HasBilateralExchange`), their implication hierarchy, contravariant pullbacks (`pullbackEmb`) proving monotonicity of `aakMinCard`, the inductive exact-cardinality Lemma 2.1 (`exists_mem_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange`), and separation witnesses (`exists_nontrivial_isAAKSystem_hasSizeExchange_not_hasBilateralExchange`, `exists_nontrivial_hasEqualCardUnionExchange_not_hasWeakExchange`).
2. **AAK Grid Construction & Directed-Exchange Dichotomy (`AAKConstruction.lean`)**:
   - Formalizes the Adiprasito–Avvakumov–Karasev partitioned grid set-system (`aakGridFamily`, `aakFinFamily`), proving atomicity, downward closure, AAK exchange, exact rank $s + (t - 1)$, exact cardinality $(t 2^s - (s + 1)(t - 1))(s + 1)^{t - 1}$, and the strict upper bound $2^{s + t \log_2(s + 1) + \log_2 t}$.
   - Proves the sharp $s > 4$ vs $s \le 4$ dichotomy for directed exchange (`hasDirectedExchange_aakGridFamily_iff_eq_one_or_le_four`) and linear $\Theta(n)$ rank / exponential size bounds when $s \le 4$ (`aakGridFamily_small_part_regime`).
3. **Asymptotic Upper Bounds on $f(n)$ & Benchmark (`AAKAsymptotics.lean`)**:
   - Instantiates $s(n) = \lceil\sqrt{n\log_2 n / 2}\rceil$ (`aakOptPartSize`) and $t(n) = \lceil n / s(n)\rceil$ (`aakOptPartCount`), proving $s(n)/\sqrt{n\log_2 n} \to 1/\sqrt{2}$ and $t(n)/\sqrt{n/\log_2 n} \to \sqrt{2}$, the asymptotic upper bounds $f(n) \le 2^{(1 + o(1))\sqrt{2 n \log_2 n}}$ (Eq. (2)) and $f(n) \le 2^{(1/2 + o(1))\sqrt{n}\log_2 n}$ (Eq. (1), together with its natural-exponential form `exists_o_aakMinCard_le_exp_sqrt_mul_log`), and the joint benchmark `aakGridFamily_two_five_and_two_four_benchmark`.
4. **Weak Exchange, Remark Condition, KNS Covering & Theorem 1 (`WeakExchange.lean`)**:
   - Formalizes the triangular staircase construction (`weakExchangeStaircaseFamily`, `staircaseFamily`), proving tightness of Lemma 2.1 both at $n = \binom{k}{2}$ (`rk = k - 1`, `exists_weakExchange_choose_two_setSystemRank_eq`) and at $n = \binom{k+1}{2} > \binom{k}{2}$ (`rk = k`, `exists_weakExchange_gt_choose_two_setSystemRank_eq`), plus all-$n$ tightness of $\mathrm{rk}(\mathcal{F}) \ge \lfloor\sqrt{2n}\rceil$ (`round (Real.sqrt (2 * n))`, Theorem 1(ii)).
   - Formalizes the exact $k$-slice hypergraph $\mathcal{F}' = \{F \in \mathcal{F} : |F| = k\}$ (`exactSliceHypergraph`) together with the Katona–Nemetz–Simonovits covering bound (`PaperLib.Combinatorics.Hypergraph.StrongIndep`, including the shifted $\binom{\alpha+1}{k}$ refinement documented in [Formalization Notes](#formalization-notes)) and proves both Theorem 1(i) ($|\mathcal{F}| \ge e^{(2 e^{-1/\sqrt{2}} + o(1))\sqrt{n}} \ge 2^{(1.42 + o(1))\sqrt{n}}$) and Theorem 1(ii) under the weaker Section 1 Remark hypothesis `HasEqualCardUnionExchange` (deriving the `HasWeakExchange` and $f(n) \ge 2^{(1.42 + o(1))\sqrt{n}}$ statements as corollaries), as well as $|\mathcal{F}| \ge 2^{\lfloor\sqrt{2n}\rceil}$ when downward closed.
5. **Directed Exchange, Recursive $s$-ary Trees & Theorem 2 (`DirectedExchange.lean`)**:
   - Proves the branching extension lemma (Lemma 3.1, `exists_disjoint_card_eq_forall_insert_mem`), constructs the recursive $s$-ary tree embedding (`directedTreeSet`) on $\Sigma_{\ell \le t} (\mathrm{Fin}\,\ell \to \mathrm{Fin}\,s)$ (Figure 1), and establishes the exact non-asymptotic bound $|\mathcal{F}| \ge \sum_{i=0}^t s^i$.
   - Instantiates $s = \lfloor \sqrt{n}/\log_2^2 n \rfloor$ and $t = \lfloor (1 - 1/\log_2 n)\sqrt{2n} \rfloor$ to prove both $|\mathcal{F}| \ge n^{\sqrt{(1/2 + o(1))n}}$ and Theorem 2's $2^{(1/2 + o(1))\sqrt{n}\log_2 n}$, plus the proper `Fin 6` witness `exists_proper_hasDirectedExchange_fin_six`.
6. **Partition Profile Set-Systems & Section 4 Claims (`SizeExchange.lean`)**:
   - Formalizes part-intersection profiles $p_A, s_A$, `sizeExchangeGridFamily`, exact rank $m + 2^{k-2}$, Claims 4.1–4.4 (including Claim 4.4(ii)'s $p_{B^*}(0) \ge s_{A^*}(j)$ and strictness witness `exists_isBlockedSizePair_exactPartProfile_zero_ne_atLeastPartProfile` showing $2 < 3$ at $m = 8, k = 5$), and `hasSizeExchange_sizeExchangeGridFamily`.
7. **General-$n$ Pullback & Theorem 3 Asymptotics (`SizeExchangeAsymptotics.lean`)**:
   - Pulls back to arbitrary $n \in \mathbb{N}$ via `sizeExchangeFinFamily` with $k(n) = (1 + o(1))\log_2 n$, proving Theorem 3(i) ($|\mathcal{F}| \le 2^{(2 + o(1)) n \log_2 \log_2 n / \log_2 n}$) and Theorem 3(ii) ($\mathrm{rk}(\mathcal{F}) \le (2 + o(1)) n / \log_2 n$), plus the $(m = 2, k = 3)$ benchmark `sizeExchangeGridFamily_two_three_benchmark`.
8. **Bilateral Exchange Triviality & Matroid Characterization (`MatroidCharacterization.lean`)**:
   - Proves that every atomic set-system on $[n]$ satisfying bilateral disjoint exchange equals the full powerset $2^{[n]}$ (`eq_univ_of_isAtomicFamily_of_hasBilateralExchange`).
   - Proves compiling counterexamples on `Fin 5` (`fin5NonMatroidFamily`, [Formalization Notes](#formalization-notes)) showing why strict augmentation $b \in B \setminus A$ is required when $|A| < |B|$, and proves the sharp characterization equating nonempty (and atomic/loopless) downward-closed `HasMatroidSizeExchange` families with independent-set families of matroids satisfying `HasNoDisjointGenerators` (and flat/subspace form `isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff_isFlat`), benchmarked on $U_{2,3}$ vs $U_{2,4}$.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:2103.14358v3`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2103_14358.*`) |
| :--- | :--- | :--- |
| Sec. 1, Defs. of atomic, downward closed, AAK exchange, $f(n)$, rank (lines 98–138) | `Basic.lean` | `IsAtomicFamily`, `setSystemRank`, `HasAAKExchange`, `IsAAKSystem`, `aakMinCard` |
| Sec. 1, Eq. (1) asymptotic upper bound on $f(n)$ (lines 112–116) | `AAKAsymptotics.lean` | `exists_o_aakMinCard_le_two_rpow_half_sqrt_mul_logb`, `eventually_aakMinCard_le_two_rpow_half_sqrt_mul_logb`, `exists_o_aakMinCard_le_exp_sqrt_mul_log` |
| Sec. 1, Construction (1.5) & exact size formula (lines 117–125) | `AAKConstruction.lean` | `aakGridFamily`, `aakFinFamily`, `isAAKSystem_aakGridFamily`, `card_aakGridFamily`, `card_aakGridFamily_lt_two_rpow` |
| Sec. 1, Eq. (2) asymptotic upper bound on $f(n)$ (lines 127–131) | `AAKAsymptotics.lean` | `aakOptPartSize`, `aakOptPartCount`, `exists_o_aakMinCard_le_two_rpow_sqrt_mul_logb`, `eventually_aakMinCard_le_two_rpow_sqrt_mul_logb` |
| Sec. 1, Theorem 1(i)–(ii), $f(n)$ lower bound, $2^{\lfloor\sqrt{2n}\rceil}$ remark, & Remark (`HasEqualCardUnionExchange`) (lines 143–163) | `Basic.lean`, `WeakExchange.lean` | `HasEqualCardUnionExchange`, `exists_tendsto_zero_exp_and_two_rpow_le_card_of_hasEqualCardUnionExchange`, `round_sqrt_two_mul_le_setSystemRank_fin_of_hasEqualCardUnionExchange`, `exists_weakExchange_fin_setSystemRank_eq_round`, `exists_tendsto_zero_two_rpow_le_aakMinCard`, `two_zpow_round_sqrt_two_mul_le_card_fin_of_isLowerSet_of_hasEqualCardUnionExchange` |
| Sec. 1, Theorem 2 & $s > 4$ vs $s \le 4$ dichotomy on Construction (1.5) (lines 175–185) | `DirectedExchange.lean`, `AAKConstruction.lean` | `exists_tendsto_zero_eventually_two_rpow_half_add_le_card`, `exists_disjoint_aakGridFamily_card_lt_not_insert`, `hasDirectedExchange_aakGridFamily_iff_eq_one_or_le_four`, `aakGridFamily_small_part_regime` |
| Sec. 1, Theorem 3(i)–(ii) (lines 189–195) | `SizeExchangeAsymptotics.lean` | `sizeExchangeFinFamily`, `exists_tendsto_zero_card_and_rank_sizeExchangeFinFamily`, `exists_sizeExchange_family_card_and_rank_bounds`, `eventually_exists_sizeExchange_family_le` |
| Sec. 2, Lemma 2.1, Eq. (2.5), exact $k$-slice, & Lemma 2.2 (KNS) (lines 207–253) | `Basic.lean`, `WeakExchange.lean`, `StrongIndep.lean` | `exists_mem_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange`, `weakExchangeStaircaseFamily`, `exists_weakExchange_choose_two_setSystemRank_eq`, `exists_weakExchange_gt_choose_two_setSystemRank_eq`, `exactSliceHypergraph`, `choose_div_choose_le_card_edges_real_of_strongIndepNum_le` |
| Sec. 3, Auxiliary $s$-ary tree $T$, Figure 1, & Lemma 3.1 (lines 259–351) | `DirectedExchange.lean` | `exists_disjoint_card_eq_forall_insert_mem`, `directedTreeSet`, `directedTreeSet_injective`, `sum_pow_le_card_of_hasDirectedExchange`, `exists_tendsto_zero_eventually_rpow_sqrt_half_add_le_card` |
| Sec. 4, Profiles $p_A, s_A$, Claims 4.1–4.4, & grid size exchange (lines 357–495) | `SizeExchange.lean` | `exactPartProfile`, `atLeastPartProfile`, `sizeExchangeGridFamily`, `setSystemRank_sizeExchangeGridFamily`, `IsBlockedSizePair.isProfileSaturated_succ`, `exists_isMaximalSizeCounterexample_nonempty_and_card_one`, `exists_isMaximalSizeCounterexample_right_card_gt_one_imp_eq_one`, `isBlockedSizePair_truncateSize_and_card_lt`, `hasSizeExchange_sizeExchangeGridFamily` |
| Sec. 5, Bilateral exchange triviality & matroid characterization (lines 499–508) | `MatroidCharacterization.lean` | `eq_univ_of_isAtomicFamily_of_hasBilateralExchange`, `HasMatroidSizeExchange`, `HasNoDisjointGenerators`, `hasNoDisjointGenerators_iff_not_exists_isFlat`, `nonempty_isLowerSet_hasMatroidSizeExchange_iff`, `isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff`, `isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff_isFlat` |

## Formalization Notes

Two minor formula and condition refinements relative to `main.tex` (`arXiv:2103.14358v3`) are documented with compiling standard-Lean-axioms counterexamples and sharp repaired theorems:

1. **Shifted denominator $\binom{\alpha + 1}{k}$ instead of $\binom{\alpha}{k}$ in the Katona–Nemetz–Simonovits inequality (`Section 2, Lemma 2.2, main.tex:248`, `arXiv:2103.14358v3`)**:
   - Line 242 defines the independence number $\alpha(\mathcal{H})$ of a $k$-uniform hypergraph $\mathcal{H}$ as the maximum cardinality of a vertex subset containing no hyperedge of $\mathcal{H}$, and Lemma 2.2 writes that if $\alpha(\mathcal{H}) \le \alpha$, then $|\mathcal{H}| \ge \binom{n}{k} / \binom{\alpha}{k}$. By definition of $\alpha(\mathcal{H}) \le \alpha$, every subset of cardinality $\alpha + 1$ (rather than $\alpha$) contains a hyperedge.
   - On `Fin 4` ($n = 4$) with $k = 2$ and $\alpha = 2$ (satisfying $1 \le k \le \alpha < n$), the $2$-edge matching $\mathcal{H} = \{\{0, 1\}, \{2, 3\}\}$ (`TauCeti.UniformHypergraph.disjointPairsFin4`) has strong independence number $\alpha(\mathcal{H}) = 2 \le 2$, yet $|\mathcal{H}| = 2 < 6 = \binom{4}{2} / \binom{2}{2}$, whereas the shifted bound $\binom{4}{2} / \binom{2 + 1}{2} = 6 / 3 = 2$ holds with equality (`not_choose_div_choose_unshifted_le_disjointPairsFin4`, `not_forall_choose_div_choose_unshifted_le_card_edges`, and `TauCeti.UniformHypergraph.card_edges_disjointPairsFin4_lt_choose_div_choose_unshifted`).
   - Replacing $\binom{\alpha}{k}$ by $\binom{\alpha + 1}{k}$ (under $1 \le k$ and $\alpha < n$) yields the sharp 1964 Katona–Nemetz–Simonovits covering theorem (`choose_div_choose_le_card_edges_real_of_strongIndepNum_le`, `TauCeti.UniformHypergraph.choose_le_card_edges_mul_choose_of_strongIndepNum_le`), and all downstream Theorem 1(i) asymptotics hold unchanged since $\binom{k}{2} + 1 \le k^2 / 2$ for every $k \ge 2$.

2. **Strict augmentation $b \in B \setminus A$ when $|A| < |B|$ and positive-rank / loopless guard in the matroid characterization (`Section 5, Concluding remarks, main.tex:506–507`, `arXiv:2103.14358v3`)**:
   - Lines 506–507 propose a common generalization of Theorems 2 and 3 to not-necessarily-disjoint sets $A, B \in \mathcal{F}$, requiring that if either $|A| = |B|$ and $A \cap B = \emptyset$, or $|A| < |B|$ (not necessarily disjoint), then there exists $b \in B$ such that $A \cup \{b\} \in \mathcal{F}$, and state that a downward-closed set-system $\mathcal{F}$ has this property if and only if $\mathcal{F}$ is the independent-set family of a matroid in which no subspace has two disjoint generators $A$ and $B$.
   - Because $A$ and $B$ may intersect when $|A| < |B|$, requiring only $b \in B$ (instead of $b \in B \setminus A$) allows picking $b \in A \cap B$ so that $A \cup \{b\} = A \in \mathcal{F}$ whenever $A$ and $B$ overlap. On `Fin 5`, $\mathcal{F} = \{S \subseteq \mathrm{Fin}\,5 : |S| \le 3\} \cup \{\{0, 1, 3, 4\}\}$ (`fin5NonMatroidFamily`) is atomic and downward closed and satisfies `HasUnstrictMatroidExchange` (`hasUnstrictMatroidExchange_fin5NonMatroidFamily`), yet is not the independent-set family of any matroid on `Fin 5` (`not_exists_matroid_indep_iff_fin5NonMatroidFamily`, `not_forall_atomic_isLowerSet_hasUnstrictMatroidExchange_iff_matroid`).
   - Additionally, if $\mathcal{F}$ is downward closed without atomicity (e.g., $\mathcal{F} = \{\emptyset\}$, representing the rank-$0$ loopy matroid on `Fin 2`), `singleton_empty_loopyOn_fin2_witness` and `not_exists_univ_indep_singleton_empty_no_disjoint_rk_eq` show why forbidding disjoint generators requires positive rank `1 ≤ M.rk A` (or `M.Loopless` when $\mathcal{F}$ is atomic). Requiring $b \in B \setminus A$ (`HasMatroidSizeExchange`) with `1 ≤ M.rk A` / `M.Loopless` yields the exact characterizations `nonempty_isLowerSet_hasMatroidSizeExchange_iff`, `isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff`, and `isAtomicFamily_isLowerSet_hasMatroidSizeExchange_iff_isFlat`.

*(Note on `arXiv:2103.14358v3` Section 4: Claim 4.4(ii) at `main.tex:479` was updated in `v3` from $p_B(0) = s_A(j)$ to $p_B(0) \ge s_A(j)$, matching `atLeastPartProfile Astar j ≤ exactPartProfile Bstar 0` in `isBlockedSizePair_truncateSize_and_card_lt`, with strict inequality $s_A(j) < p_B(0)$ witnessed at $m = 8, k = 5$ by `exists_isBlockedSizePair_exactPartProfile_zero_ne_atLeastPartProfile`.)*

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2103_14358/Basic.lean` | 1,381 |
| `Papers/arxiv_2103_14358/AAKConstruction.lean` | 1,012 |
| `Papers/arxiv_2103_14358/AAKAsymptotics.lean` | 530 |
| `Papers/arxiv_2103_14358/WeakExchange.lean` | 1,448 |
| `Papers/arxiv_2103_14358/DirectedExchange.lean` | 1,097 |
| `Papers/arxiv_2103_14358/SizeExchange.lean` | 1,387 |
| `Papers/arxiv_2103_14358/SizeExchangeAsymptotics.lean` | 512 |
| `Papers/arxiv_2103_14358/MatroidCharacterization.lean` | 970 |
| `Papers/arxiv_2103_14358.lean` | 144 |
| **Total (`Papers/arxiv-2103.14358*`)** | **8,481** |
