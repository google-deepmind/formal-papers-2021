# Formalization of `arXiv:2110.07648`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: *Poset Ramsey numbers: large Boolean lattice versus a fixed poset*
**Authors**: Maria Axenovich and Christian Winter
**Source**: `Ramsey_Qn_V-preprint.tex`
**Modules**: `Papers.arxiv_2110_07648.*` (`Papers/arxiv_2110_07648/`)

## Formalization Notes

Source file: `Ramsey_Qn_V-preprint.tex`
(*Poset Ramsey numbers: large Boolean lattice versus a fixed poset*, by Maria Axenovich and Christian Winter).

Each note below records the exact `.tex` citation, mathematical counterexample, compiling Lean disproof satisfying all remaining original hypotheses, and sharp amended theorem.

---

### Note 1: `\min` vs. `\max` in Proposition 11

1. **Source location**:
   `Ramsey_Qn_V-preprint.tex`, Section 2.5, Proposition 11 (lines 540–543):
   > *"Let $k\in\mathbb{N}$. Let $\mathcal{Y}$ and $A$ be two disjoint sets with $|\mathcal{Y}|=k$ and $|A| \ge k\cdot \min \{\log k + \log \log k, 11\}$. Then $\mathcal{Q}(A\cup\mathcal{Y})$ contains a $\mathcal{Y}$-shrub."*

2. **Mathematical explanation & counterexample**:
   The hypothesis writes `\min\{\log k + \log\log k, 11\}` where `\max\{\log k + \log\log k, 11\}` is intended. Indeed, on line 551 of the authors' own proof, the block size $\ell \in \mathbb{N}$ satisfying $\binom{\ell}{\lfloor \ell / 2\rfloor} \ge k$ is bounded above by $\ell \le \log_2 k + \log_2 \log_2 k$ for $k \ge 256$ and by $\ell \le 11$ for $k \le 256$, which requires $|A| \ge k \ell$ via $\max\{\log_2 k + \log_2 \log_2 k, 11\}$ across all $k \in \mathbb{N}$ (and Section 4, line 979, likewise invokes Proposition 11 with $|A_{\mathcal{Y}}| \ge k(\log k + \log \log k)$ for large $k$).

   Under the literal `\min` bound, for $k = 16384 = 2^{14}$ we have $\min\{\log_2 k + \log_2 \log_2 k, 11\} = \min\{14 + \log_2 14, 11\} = 11$. Taking disjoint sets $\mathcal{Y}, A \subseteq \mathrm{Fin}(12 \cdot 16384)$ with $|\mathcal{Y}| = 16384$ and $|A| = 11 \cdot 16384$ satisfies $|A| \ge k \cdot \min\{\log_2 k + \log_2 \log_2 k, 11\}$, yet any $\mathcal{Y}$-shrub embeds $\mathcal{O}(\mathcal{Y})$ injectively into $\mathcal{Q}(A \cup \mathcal{Y})$, which is impossible since
   $$|\mathcal{Q}(A \cup \mathcal{Y})| = 2^{12 \cdot 16384} = 4096^{16384} < (16384 / e)^{16384} \le 16384! \le |\mathcal{O}(\mathcal{Y})|.$$

3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2110_07648.not_exists_isShrub_of_card_ge_min_counterexample` in `Papers/arxiv_2110_07648/FactorialShrub.lean`.

4. **Sharp amended Lean theorem**:
   `Papers.arxiv_2110_07648.exists_isShrub_of_card_ge_max` in `Papers/arxiv_2110_07648/FactorialShrub.lean` (replacing `min` with `max`, derived from the general binomial-threshold construction `Papers.arxiv_2110_07648.exists_isShrub_of_card_ge_mul_choose`).

---

### Note 2: Omitted Standing Finiteness Assumption on Posets $P$ (Lemma 5, Dual, and Theorem 2)

1. **Source location**:
   - `Ramsey_Qn_V-preprint.tex`, Section 1, line 138: the standing finiteness convention `%Here, unless specified, we deal with finite sets and the inclusion relation.` is commented out in the `.tex` source, and Section 2.1 (lines 234–236) defines a poset $(P, \le_P)$ without restricting $P$ to be finite.
   - Section 2.2, Lemma 5 (line 265) and its $V$-dual remark (line 286):
     > *"A poset is $\Lambda$-free if and only if it is an independent collection of up-trees."*
     > *"Similarly to Lemma 5 a poset is $V$-free if and only if it is an independent collection of down-trees."*
   - Section 1, Theorem 2 (lines 192–196):
     > *"For every poset $P$ there is a constant $c_P$ and an integer $n_0$ such that the following holds for $n>n_0$. If $P$ contains $\Lambda$ or $V$ as a subposet, then $R(P,Q_n)\ge n+\frac{1}{15}\frac{n}{\log n}$. If $P$ contains neither $\Lambda$ nor $V$ as a subposet, then $R(P,Q_n)\le n + c_P$."*

   *(Note: The $\Leftarrow$ direction of Lemma 5 (`Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_of_sUnion_indep_upTrees`) and all of Corollary 6 (line 288: a poset avoids both $\Lambda$ and $V$ iff it is an independent collection of chains, `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_and_dual_iff_isIndepChainCover`) hold **unconditionally** for arbitrary — possibly infinite — partial orders $P$, and are formalized without `[Finite P]`.)*

2. **Mathematical explanation & counterexamples**:
   - **Lemma 5 ($\Rightarrow$) and its $V$-dual**: By Section 2.2 (lines 257–262), every up-tree (resp. down-tree) is required to have a unique minimal (resp. maximal) root. The infinite linear order $P = \mathbb{Z}$ is a chain, hence both $\Lambda$-free and $V$-free, yet any decomposition of $\mathbb{Z}$ into pairwise independent nonempty subposets must place all of $\mathbb{Z}$ into a single piece, which has neither a minimal element nor a maximal element.
   - **Theorem 2, both branches**: Every host Boolean lattice $Q_N = \mathcal{Q}(\mathrm{Fin}\,N)$ is finite of size $2^N$. For any infinite poset $P$, the constant blue coloring of $Q_N$ admits neither a blue induced copy of $P$ (by injectivity) nor a red induced copy of the nonempty poset $Q_n$. In particular:
     - For the $(\Lambda, V)$-free branch, $P = \mathbb{N}$ avoids both $\Lambda$ and $V$, yet no $N \in \mathbb{N}$ has the Ramsey property for $(\mathbb{N}, Q_n)$.
     - For the $(\Lambda \text{ or } V)$-containing branch, $P = \mathbb{N} \oplus \Lambda$ contains an induced copy of $\Lambda$, yet `{N : ℕ | IsPosetRamsey₂ N P Q_n} = ∅`, so under `sInf ∅ = 0` we have $R(P, Q_n) = 0 < n + \frac{1}{15}\frac{n}{\log_2 n}$ for every $n \ge 2$.

3. **Lean 4 counterexample and formalization**:
   - Lemma 5 ($\Rightarrow$): `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_and_not_isIndepUpTreeCover_int` in `Papers/arxiv_2110_07648/StructureAndShift.lean`.
   - Dual of Lemma 5 ($\Rightarrow$): `Papers.arxiv_2110_07648.isPosetPatternFree_dual_fanPoset_two_and_not_isIndepDownTreeCover_int` in `Papers/arxiv_2110_07648/StructureAndShift.lean`.
   - Theorem 2, $(\Lambda, V)$-free branch: `Papers.arxiv_2110_07648.not_isPosetRamsey₂_nat` in `Papers/arxiv_2110_07648/StructureAndShift.lean`.
   - Theorem 2, $(\Lambda \text{ or } V)$-containing branch: `Papers.arxiv_2110_07648.not_dichotomy_lower_nat_sum_fanPoset_two` in `Papers/arxiv_2110_07648/MainResults.lean`.

4. **Sharp amended Lean theorems**:
   Adding `[Finite P]` yields the exact equivalences and dichotomy:
   - `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_iff_isIndepUpTreeCover` and `Papers.arxiv_2110_07648.isPosetPatternFree_dual_fanPoset_two_iff_isIndepDownTreeCover` in `Papers/arxiv_2110_07648/StructureAndShift.lean`.
   - `Papers.arxiv_2110_07648.posetRamsey₂_le_add_chainRamseyOffset`, `Papers.arxiv_2110_07648.posetRamsey₂_ge_of_hasPosetPattern_fanPoset_two_or_dual`, and `Papers.arxiv_2110_07648.posetRamsey₂_dichotomy` in `Papers/arxiv_2110_07648/MainResults.lean` (with explicit constant `Papers.arxiv_2110_07648.chainRamseyOffset P = 2 * |\min(P)| + |P|`).

## Source & Attribution

- **Title**: *Poset Ramsey numbers: large Boolean lattice versus a fixed poset*
- **Author(s)**: Maria Axenovich, Christian Winter
- **Copyright**: Copyright © 2021 Maria Axenovich, Christian Winter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07648 (`arXiv:2110.07648v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For posets $P$ and $Q$, the two-color off-diagonal Boolean-lattice poset Ramsey number $R(P, Q)$ (`Papers.arxiv_2110_07648.posetRamsey₂ P Q`) is the smallest dimension $N \in \mathbb{N}$ such that every blue/red (`false`/`true`) coloring of $Q_N = \mathrm{Finset}(\mathrm{Fin}\,N)$ contains either a blue induced copy of $P$ or a red induced copy of $Q$.

Axenovich and Winter establish a sharp jump in the growth of $R(P, Q_n) - n$ as $n \to \infty$ governed by the 2-fan poset $\Lambda = \mathrm{FanPoset}\,2$ (one top element above two incomparable leaves) and its order dual $V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$:

- **Asymptotics for $\Lambda$ and $Q_2$** (Theorem 3, Theorem 1, Corollary 4):
  For every $\varepsilon > 0$ and all sufficiently large $n$,
  $$n + \frac{1}{15}\frac{n}{\log_2 n} \le R(\Lambda, Q_n) \le R(Q_2, Q_n) \le n + (2 + \varepsilon)\frac{n}{\log_2 n},$$
  and tighter for $\Lambda$ on the upper side: $R(\Lambda, Q_n) \le n + (1 + \varepsilon)\frac{n}{\log_2 n}$. Consequently, $R(Q_2, Q_n) - n = \Theta(n / \log_2 n)$.
- **Forbidden-fan dichotomy for finite posets $P$** (Theorem 2):
  For every finite poset $P$, either $P$ contains an induced copy of $\Lambda$ or $V$, in which case $R(P, Q_n) \ge n + \frac{1}{15}\frac{n}{\log_2 n}$ for all sufficiently large $n$, or $P$ avoids both $\Lambda$ and $V$, in which case $R(P, Q_n) \le n + c_P$ for all $n \in \mathbb{N}$ with explicit constant $c_P = 2|\min(P)| + |P|$ (`Papers.arxiv_2110_07648.chainRamseyOffset P`).

The proof combines two independent pillars: an exact exclusive-or **duality theorem** (Theorem 12) in $\mathcal{Q}(X \cup \mathcal{Y})$ between red $X$-good Boolean cubes and blue $\mathcal{Y}$-shrubs (embeddings of the factorial tree $\mathcal{O}(\mathcal{Y})$ preserving intersections with $\mathcal{Y}$), and a **probabilistic $\mathcal{Y}$-framework coloring** (Theorem 18) of $Q_N$ whose blue class is a union of pairwise independent shifted shrubs (hence $\Lambda$-free) covering every $k$-subset $\mathcal{Y}$ for $k = \lfloor \frac{10}{216} N / \ln N \rfloor$.

## Module Architecture & Source Correspondence

| Module | Source sections & items | Main declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2110_07648/StructureAndShift.lean` | §1 (line 172), §2.1–2.3 (Lemma 5, Corollary 6, Lemma 7, Lemma 8, Corollary 9, Theorem 1 upper bound) | `Papers.arxiv_2110_07648.IsPosetRamsey₂`, `Papers.arxiv_2110_07648.posetRamsey₂`, `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_one`, `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_iff_isIndepUpTreeCover`, `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_and_dual_iff_isIndepChainCover`, `Papers.arxiv_2110_07648.IsGoodCubeEmbedding`, `Papers.arxiv_2110_07648.exists_red_goodCubeCopy_or_blue_prefixChain`, `Papers.arxiv_2110_07648.exists_cubeCopy_disjoint_of_isEmpty_chain`, `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_upper` |
| `Papers/arxiv_2110_07648/FactorialShrub.lean` | §2.4–2.5 (Proposition 10, Proposition 11) | `Papers.arxiv_2110_07648.FactorialTree`, `Papers.arxiv_2110_07648.IsGoodTreeEmbedding`, `Papers.arxiv_2110_07648.IsShrub`, `Papers.arxiv_2110_07648.IsShrubOn`, `Papers.arxiv_2110_07648.IsWeakShrub`, `Papers.arxiv_2110_07648.isShrub_of_isWeakShrub`, `Papers.arxiv_2110_07648.not_exists_isShrub_of_card_ge_min_counterexample`, `Papers.arxiv_2110_07648.exists_isShrub_of_card_ge_max` |
| `Papers/arxiv_2110_07648/Duality.lean` | §3 (Observation 14, Lemma 15, Corollary 16, Lemma 17, Theorem 12, Corollary 13) | `Papers.arxiv_2110_07648.IsEmbeddableWitness`, `Papers.arxiv_2110_07648.IsEmbeddable`, `Papers.arxiv_2110_07648.not_isEmbeddable_empty_iff`, `Papers.arxiv_2110_07648.isEmbeddable_iff`, `Papers.arxiv_2110_07648.exists_blue_not_isEmbeddable_of_not_isEmbeddable`, `Papers.arxiv_2110_07648.hasMonoWeakShrub_of_not_isEmbeddable_empty`, `Papers.arxiv_2110_07648.not_hasMonoGoodCubeCopy_and_hasMonoShrub`, `Papers.arxiv_2110_07648.duality_xor`, `Papers.arxiv_2110_07648.not_hasMonoGoodCubeCopy_iff_hasMonoShrub`, `Papers.arxiv_2110_07648.not_hasMonoPosetCopy_finset_iff_forall_hasMonoShrubOn` |
| `Papers/arxiv_2110_07648/RandomShrubColoring.lean` | §4 (Theorem 18, Claims 1–3) | `Papers.arxiv_2110_07648.isUpTree_factorialTree`, `Papers.arxiv_2110_07648.ShrubFramework`, `Papers.arxiv_2110_07648.indepSubposets_shiftedShrub`, `Papers.arxiv_2110_07648.exists_shrubFramework_family_not_inter_subset`, `Papers.arxiv_2110_07648.exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn` |
| `Papers/arxiv_2110_07648/MainResults.lean` | §1 & §5 (Theorem 3, Theorem 1, Corollary 4, Theorem 2) | `Papers.arxiv_2110_07648.posetRamsey₂_fanPoset_two_bounds`, `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_bounds`, `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_sub_isTheta`, `Papers.arxiv_2110_07648.chainRamseyOffset`, `Papers.arxiv_2110_07648.posetRamsey₂_dichotomy` |

## Canonical Carriers

Built directly on `Finset (Fin N)`, `OrderEmbedding` (`↪o`), `OrderIso` (`≃o`), `OrderDual` (`ᵒᵈ`), `Asymptotics.IsTheta` (`=Θ[Filter.atTop]`), and reusable `PaperLib` infrastructure in `PaperLib.Order.Hom.PatternAvoidance` (`HasPosetPattern`, `IsPosetPatternFree`), `PaperLib.Combinatorics.Ramsey.PosetRamsey` (`Order.FanPoset`, `Order.HasMonoPosetCopy`, `Order.IsPosetRamsey`, `Order.posetRamsey`), and `PaperLib.Order.Extension.ForestPoset` (`Order.IsForestPoset`, `Order.IsDualForestPoset`), together with Sperner's theorem (`IsAntichain.card_le_centralBinom` from Mathlib) and exact finite-counting first-moment bounds (substituting for Chernoff + union bound in Section 4).
