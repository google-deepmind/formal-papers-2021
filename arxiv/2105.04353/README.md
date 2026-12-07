# On the Sum of Chemical Reactions (`arXiv:2105.04353`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of the paper *"On the sum of chemical reactions"* by Linard
Hoessly, Carsten Wiuf, and Panqiu Xia (`sum_arxiv.tex`,
`arXiv:2105.04353`).

## Formalization Notes

The notes below record five mathematical statement discrepancies identified while formalizing
Linard Hoessly, Carsten Wiuf, and Panqiu Xia, *"On the sum of chemical reactions"*
(`sum_arxiv.tex`, `arXiv:2105.04353`, DOI:
`10.1017/S0956792522000146`) in Lean 4 under standard Lean axioms. For each item, we record the
compiled TeX location, the mathematical explanation, a compiling counterexample on canonical
carriers satisfying all standing and local hypotheses, and the sharp amended theorem(s).

---

### 1. Inverted strict-inequality direction in left cancellation (Section 2, Proposition 2.7(ii), ``, ``, line 261)

- **Source location**: `sum_arxiv.tex`, Section 2,
  Proposition 2.7(ii) (``, ``, line 261):
  *"Suppose that $r_2 \oplus r_1 = r_2 \oplus \widetilde{r}_1$ and $y_1 \ll y_2'$. Then,
  $r_1 = \widetilde{r}_1$."*
- **Explanation**: Right cancellation in Proposition 2.7(i) (``, line 259) assumes
  $r_1 \oplus r_2 = \widetilde{r}_1 \oplus r_2$ with $y_2 \ll y_1'$, ensuring
  $0 \vee (y_2 - y_1') = 0$ and $0 \vee (y_1' - y_2) = y_1' - y_2 \gg 0$. Passing to the left-hand
  counterpart by reaction-inversion duality (`rinv_rsum`) interchanges the roles of $(r_1, r_2)$
  and swaps reactants with products, requiring $y_2' \ll y_1$ rather than $y_1 \ll y_2'$. When
  $y_1 \ll y_2'$, the truncated term $0 \vee (y_1 - y_2')$ vanishes for every $\widetilde{y}_1 \le y_2'$,
  losing information about $y_1$. Specifically, for any $n \ge 1$ with all-ones vector
  $\mathbf{1} \in \mathbb{N}_0^n$, the three non-diagonal reactions
  $$r_2 = (0, 2\mathbf{1}), \qquad r_1 = (0, \mathbf{1}), \qquad \widetilde{r}_1 = (\mathbf{1}, 2\mathbf{1})$$
  satisfy $r_2 \oplus r_1 = (0, 3\mathbf{1}) = r_2 \oplus \widetilde{r}_1$ as well as both
  $y_1 \ll y_2'$ and $\widetilde{y}_1 \ll y_2'$, while $r_1 \neq \widetilde{r}_1$.
- **Compiling counterexample** (`Papers/arxiv_2105_04353/ReactionSum.lean`):
  - `Papers.arxiv_2105_04353.ReactionNetwork.erratum_exists_rsum_left_not_cancel_of_coordStrictLt`
- **Sharp amended theorem** (`Papers/arxiv_2105_04353/ReactionSum.lean`):
  - `Papers.arxiv_2105_04353.ReactionNetwork.rsum_left_cancel_of_coordStrictLt` (proving left
    cancellation under $y_2' \ll y_1$, i.e., `r₂.2 ≪ r₁.1`, with non-strict sharpness witnessed by
    `exists_rsum_left_not_cancel_of_le`).

---

### 2. Non-uniqueness of fixed-target diagonal reaction inverses in the presence of catalytic species (Section 2, lines 285–287)

- **Source location**: `sum_arxiv.tex`, Section 2, lines
  285–287:
  *"For any $r = (y, y') \in \mathbb{N}_0^n \times \mathbb{N}_0^n$, let $r^{-1} = (y', y)$ be the
  inverse of $r$. Then, $r \oplus r^{-1} = (y, y)$, and $r^{-1} \oplus r = (y', y')$. The inverse
  is unique..."*
- **Explanation**: Both equations $r \oplus r' = (y, y)$ and $r' \oplus r = (y', y')$ with fixed
  targets $(y, y)$ and $(y', y')$ are equivalent to the single conjunction $r' \sim r^{-1}$ and
  $r' \le r^{-1}$ (`rsum_eq_diag_fst_iff`, `rsum_eq_diag_snd_iff`). Whenever $y \wedge y' \neq 0$
  (equivalently, when $r$ has a catalytic species), subtracting $d = y \wedge y'$ yields a distinct
  reaction $r' = (y' - d, y - d) \neq r^{-1}$ satisfying both $r \oplus r' = (y, y)$ and
  $r' \oplus r = (y', y')$. Explicitly, for $n \ge 1$, the non-diagonal reactions
  $r = (2\mathbf{1}, \mathbf{1})$ and $r' = (0, \mathbf{1})$ satisfy
  $r \oplus r' = (2\mathbf{1}, 2\mathbf{1}) = (r.1, r.1)$ and
  $r' \oplus r = (\mathbf{1}, \mathbf{1}) = (r.2, r.2)$ while $r' \neq (\mathbf{1}, 2\mathbf{1}) = r^{-1}$.
- **Compiling counterexample** (`Papers/arxiv_2105_04353/Algebra.lean`):
  - `Papers.arxiv_2105_04353.ReactionNetwork.erratum_exists_rsum_eq_diag_ne_rinv`
- **Sharp repaired characterizations** (`Papers/arxiv_2105_04353/Algebra.lean`):
  - `Papers.arxiv_2105_04353.ReactionNetwork.forall_rsum_eq_diag_fst_iff_inf_eq_zero`,
    `Papers.arxiv_2105_04353.ReactionNetwork.eq_rinv_iff_rsum_eq_diag`, and
    `Papers.arxiv_2105_04353.ReactionNetwork.rinv_eq_iff_rsum_eq_diag` (uniqueness of
    $r \oplus r' = (r.1, r.1)$ holds if and only if $r.1 \sqcap r.2 = 0$),
  - `Papers.arxiv_2105_04353.ReactionNetwork.eq_rinv_iff_mutual_rsum_eq_diag` (unconditional
    uniqueness under the mutual condition $r \oplus r' = (r.1, r.1) \land r' \oplus r = (r'.1, r'.1)$),
  - `Papers.arxiv_2105_04353.ReactionNetwork.isGreatest_rsum_eq_diag_fst` and
    `Papers.arxiv_2105_04353.ReactionNetwork.isGreatest_rsum_eq_diag_snd` ($r^{-1}$ is
    unconditionally the greatest element solving either diagonal equation).

---

### 3. Exclusion of the neutral $k = 0$ burst reaction $G \to G$ from $\mathcal{R}_{\mathcal{U},\mathcal{F}}^*$ (Section 4, Examples 4.1 & 4.4, lines 512 and 584)

- **Source location**: `sum_arxiv.tex`, Section 4,
  Example 4.1 (``, line 512) and Example 4.4 (line 584):
  $$\mathcal{R}_{\mathcal{U},\mathcal{F}}^* = \{P \to 0\} \cup \{G \to G + kP \mid k \in \mathbb{N}_0\}.$$
- **Explanation**: With $\mathbb{N}_0 = \{0, 1, 2, \dots\}$ (line 176), the $k = 0$ term in
  $\{G \to G + kP \mid k \in \mathbb{N}_0\}$ is the diagonal pair $(G, G) \sim (0, 0)$. However,
  Definition 4.2 (`\eqref{eq:ruf}`, line 540) explicitly removes all elements equivalent to
  $(0, 0)$ when forming $\mathcal{R}_{\mathcal{U},\mathcal{F}}$ so that
  $\mathcal{R}_{\mathcal{U},\mathcal{F}}^*$ remains a valid reaction network (Section 3, line 339).
  Since $(G, G)$ is also absent from $\mathcal{R}_0 = \{P \to 0\}$, $(G, G)$ does not belong to
  $\mathcal{R}_{\mathcal{U},\mathcal{F}}^*$ in either example; the exact burst family is indexed by
  positive integers $k \ge 1$.
- **Compiling counterexamples** (`Papers/arxiv_2105_04353/EliminationExamples.lean`):
  - `Papers.arxiv_2105_04353.ReactionNetwork.erratum_geneProteinRN_zero_burst_notMem`
  - `Papers.arxiv_2105_04353.ReactionNetwork.erratum_geneMrnaProteinRN_zero_burst_notMem`
- **Sharp amended theorems** (`Papers/arxiv_2105_04353/EliminationExamples.lean`):
  - `Papers.arxiv_2105_04353.ReactionNetwork.reducedRN_geneProteinRN`
  - `Papers.arxiv_2105_04353.ReactionNetwork.reducedRN_geneMrnaProteinRN`

---

### 4. full-species eliminability $\mathcal{U} = \mathcal{S}$ in the presence of inflow reactions $0 \to y'$ (Section 4, line 625)

- **Source location**: `sum_arxiv.tex`, Section 4, trivial
  cases of eliminable species, item (iii) (line 625):
  *"If $\mathcal{U} = \mathcal{S}$, then $\mathcal{R}_0 = \emptyset$,
  $\mathcal{R}_{\mathcal{U}} = \mathcal{R}_{\mathcal{U}}' = \mathcal{R}$ and hence this is a
  special case of (i) with $\mathcal{R}_{\mathcal{U},\mathcal{F}}^* = \emptyset$."*
- **Explanation**: For any inflow reaction $0 \to y' \in \mathcal{R}$ with $y' \neq 0$ (such as
  $0 \to R$ in the single-gene expression network of Section 1, line 149), the reactant complex is
  $0$ with empty support, so $0 \to y' \in \mathcal{R}_{\mathcal{S}}' \setminus \mathcal{R}_{\mathcal{S}}$
  and $\mathcal{R}_{\mathcal{S}} \neq \mathcal{R}$. In particular, for $n \ge 1$ and the reaction
  network $\mathcal{R} = \{0 \to S_0\}$, one has $\mathcal{R}_{\mathcal{S}} = \emptyset$, forcing
  $\mathcal{F} = \emptyset$ and $\mathrm{cl}(\mathcal{F}) = \{(0, 0)\}$; taking
  $r_0 = (0, S_0) \in \mathcal{R}_{\mathcal{S}}'$ and $r_1 = (0, 0)$ yields
  $r_0 \oplus r_1 \notin \overline{\mathcal{R}}_{\mathcal{S}}$, while
  $r_0 \oplus r_1 \oplus r_2 = (0, S_0) \notin \overline{\mathcal{R}}_0 = \{(0, 0)\}$ for every
  $r_2 \in \mathrm{cl}(\emptyset)$. Thus $\mathcal{S}$ is not eliminable in $\mathcal{R}$ for any
  $\mathcal{F}$. (The companion identity $\mathcal{R}_{\mathcal{S},\mathcal{F}}^* = \emptyset$ does
  hold unconditionally for every reaction network $\mathcal{R}$.)
- **Compiling counterexample** (`Papers/arxiv_2105_04353/Elimination.lean`):
  - `Papers.arxiv_2105_04353.ReactionNetwork.erratum_not_isEliminable_univ_of_inflow`
- **Sharp amended theorems** (`Papers/arxiv_2105_04353/Elimination.lean`):
  - `Papers.arxiv_2105_04353.ReactionNetwork.isEliminable_univ_of_no_inflow`
  - `Papers.arxiv_2105_04353.ReactionNetwork.forall_isEliminable_univ_iff_no_inflow`
    (characterizing eliminability of $\mathcal{S}$ for all $\mathcal{F} \subseteq \mathcal{R}_{\mathcal{S}}$
    by `∀ r ∈ R, r.1 = 0 → r.2 = 0`), alongside unconditional
    `Papers.arxiv_2105_04353.ReactionNetwork.IsReactionNetwork.reducedRN_univ`.

---

### 5. Fast-closure domain $\mathcal{F}_0 \subseteq \mathrm{cl}(\mathcal{F})$ vs. $\mathcal{F}_0 \subseteq \mathrm{cl}(\mathcal{R})$ in Theorem 5.1(iv) (Section 5, ``, ``, line 751)

- **Source location**: `sum_arxiv.tex`, Section 5,
  Theorem 5.1(iv) (``, ``, line 751):
  *"$\mathcal{R}_{\mathcal{U},\mathcal{F}}^*$ is weakly reversible if there exists
  $\mathcal{F}_0 \subseteq \mathrm{cl}(\mathcal{R})$ such that
  $(\mathcal{R} \setminus \mathcal{R}_{\mathcal{U}}) \cup \mathcal{F}_0$ is weakly reversible and
  $(*)$ holds."*
- **Explanation**: In the proof of Theorem 5.1(iv) on lines 776–779, contiguous $\mathcal{U}$-touching
  segments $y_i \to y_{i+1}, \dots, y_{j-1} \to y_j \in \mathcal{F}_0$ are summed to deduce
  $(y_i, y_j) \in \mathrm{cl}(\mathcal{F})$ so that $(y_{i-1}, y_j)$ defines a contracted reaction in
  $\mathcal{R}_{\mathcal{U},\mathcal{F}}$; likewise, Example 5.3(iii) on line 805 tests Theorem
  5.1(iv) against subsets $\mathcal{F}_0 \subseteq \mathrm{cl}(\mathcal{F})$. Under the broader
  literal condition $\mathcal{F}_0 \subseteq \mathrm{cl}(\mathcal{R})$, steps in $\mathcal{F}_0$ may
  use slow reactions from $\mathcal{R}_{\mathcal{U}} \setminus \mathcal{F}$ that do not survive in
  $\mathcal{R}_{\mathcal{U},\mathcal{F}}^*$. Explicitly, on three species
  (`0 = S₁`, `1 = S₂`, `2 = U₁`), let
  $$\mathcal{R} = \{S_1 \to S_2,\ S_2 \rightleftharpoons U_1,\ U_1 \to S_1\}, \qquad
    \mathcal{U} = \{U_1\}, \qquad \mathcal{F} = \{U_1 \to S_2\}, \qquad
    \mathcal{F}_0 = \mathcal{R}_{\mathcal{U}} \subseteq \mathrm{cl}(\mathcal{R}).$$
  Then $\mathcal{R}$ is a reaction network, $\mathcal{U}$ consists of intermediate (hence
  non-interacting) species, $\mathcal{U}$ is eliminable with respect to $\mathcal{F}$,
  $(\mathcal{R}_{\mathcal{U}}' \setminus \mathcal{R}_{\mathcal{U}}) \cup \mathcal{F} = \{S_2 \rightleftharpoons U_1\}$
  is reversible so $(*)$ holds, and
  $(\mathcal{R} \setminus \mathcal{R}_{\mathcal{U}}) \cup \mathcal{F}_0 = \mathcal{R}$ is weakly
  reversible, yet $\mathcal{R}_{\mathcal{U},\mathcal{F}}^* = \{S_1 \to S_2\}$ is not weakly
  reversible. Replacing $\mathcal{F}_0 \subseteq \mathrm{cl}(\mathcal{R})$ with the intended
  fast-closure condition $\mathcal{F}_0 \subseteq \mathrm{cl}(\mathcal{F})$ makes the proof and
  statement hold in full generality.
- **Compiling counterexample** (`Papers/arxiv_2105_04353/ReducedReversibility.lean`):
  - `Papers.arxiv_2105_04353.ReactionNetwork.erratum_exists_not_isWeaklyReversibleSet_reducedRN_of_subset_rcl`
- **Sharp amended theorem** (`Papers/arxiv_2105_04353/ReducedReversibility.lean`):
  - `Papers.arxiv_2105_04353.ReactionNetwork.IsNonInteracting.isWeaklyReversibleSet_reducedRN`

## Source & Attribution

- **Title**: *On the sum of chemical reactions*
- **Author(s)**: Linard Hoessly, Carsten Wiuf, Panqiu Xia
- **Copyright**: Copyright © 2022 Linard Hoessly, Carsten Wiuf, Panqiu Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.04353 (`arXiv:2105.04353v2`); DOI: https://doi.org/10.1017/S0956792522000146; Cambridge University Press Mathematics (Rank #144)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, lemma, theorem, corollary, inline construction, sharpness claim,
and numbered example in Sections 1–5 of `sum_arxiv.tex` is
formalized inside `namespace Papers.arxiv_2105_04353.ReactionNetwork` and verified solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
megatheorems, or unproved conjecture hypotheses. In particular, the Hopcroft–Pansiot exponential
reachability bound (`[22, Lemma 2.8]`) cited in Section 3 to establish the existence of a reaction
network with non-semilinear reaction-sum closure is proved directly from elementary arithmetic and
Mathlib's `IsLinearSet` / `IsSemilinearSet` API in `Semilinear.lean`.

Five statement discrepancies in the compiled source text—left-cancellation inequality direction in
Proposition 2.7(ii), fixed-target diagonal inverse uniqueness when catalytic species are present,
exclusion of neutral $k = 0$ burst reactions from $\mathcal{R}_{\mathcal{U},\mathcal{F}}^*$ in
Examples 4.1 and 4.4, failure of full-species eliminability $\mathcal{U} = \mathcal{S}$ under
inflow reactions $0 \to y'$, and $\mathcal{F}_0 \subseteq \mathrm{cl}(\mathcal{F})$ versus
$\mathcal{F}_0 \subseteq \mathrm{cl}(\mathcal{R})$ in Theorem 5.1(iv)—are accompanied by compiling
counterexamples on canonical carriers together with sharp amended theorems; see
`## Formalization Notes`.

## Canonical Carriers

- **Stoichiometric complexes & states**: `Fin n → ℕ` with coordinatewise `Pi` lattice/order
  operations and integer embedding `toIntVec : (Fin n → ℕ) → (Fin n → ℤ)` (`toIntVecHom`).
- **Chemical reactions**: `(Fin n → ℕ) × (Fin n → ℕ)` with binary reaction sum `rsum` (`⊕ᵣ`),
  monoid wrapper `ReactionSumMonoid n`, ordered sequence sums `rsumList` and `rsumFin`, reaction
  inverse `rinv`, setwise inverse `rinvSet`, net stoichiometric gain `netGain`, stoichiometric
  equivalence `ReactionEquiv` (`≈ᵣ`), quotient group `ReactionQuotient n ≃+ (Fin n → ℤ)`, and
  reaction-sum closure `rcl`.
- **Stochastic propensities & kinetics**: `TransitionIntensity n := ((Fin n → ℕ) × (Fin n → ℕ)) → (Fin n → ℕ) → NNReal`,
  Markov displacement jump rate `jumpRate`, and stochastic mass-action intensity
  `massActionIntensity`.
- **Linear & semilinear sets**: Mathlib's `IsLinearSet` and `IsSemilinearSet`
  (`Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs`).

## Source-to-Lean Correspondence

| Compiled Source Item (`sum_arxiv.tex`) | Module | Key Declarations (`Papers.arxiv_2105_04353.ReactionNetwork.*`) |
|:--- |:--- |:--- |
| Sec. 1, Single-gene expression RN & reachability (lines 148–153) | `EliminationExamples.lean` | `singleGeneRN`, `isReactionNetwork_singleGeneRN`, `singleGeneRN_translation_rsumList`, `leadsTo_singleGeneRN_direct`, `leadsTo_singleGeneRN_indirect`, `rcl_singleGeneRN`, `reachableStates_singleGeneRN` |
| Sec. 1 & Sec. 3, Mass-action propensities & Markov jump rates (lines 154–158, 359–384) | `Reachability.lean` | `TransitionIntensity`, `jumpRate`, `massActionIntensity`, `massActionIntensity_eq_div_prod_factorial`, `IsCompatibleIntensity`, `IsWeaklyCompatibleIntensity`, `isCompatibleIntensity_massActionIntensity`, `IsActiveOn`, `IsActiveSeqOn` |
| Sec. 2, Def. 2.1 (``) & Prop. 2.2 (``) (lines 179–202) | `ReactionSum.lean` | `rsum`, `toIntVec_rsum_fst`, `toIntVec_rsum_snd`, `rsum_assoc`, `zero_rsum`, `rsum_zero`, `ReactionSumMonoid`, `instAddMonoidReactionSumMonoid`, `exists_rsum_ne_comm`, `not_commutative_rsum`, `ReactionSumMonoid.not_commutative_add` |
| Sec. 2, Prop. 2.3 (``) (lines 205–215) | `ReactionSum.lean` | `rsum_of_fst_eq_zero`, `rsum_of_snd_eq_zero`, `rsum_of_diag`, `fst_snd_le_rsum`, `rsum_le_add`, `rsum_eq_fst_snd_iff`, `rsum_eq_add_iff` |
| Sec. 2, Prop. 2.4 (``) (lines 219–236) | `ReactionSum.lean` | `netGain`, `netGain_rsum`, `rsum_fst_le_iff`, `rsum_snd_le_iff`, `eq_rsum_of_netGain_and_fst_le`, `eq_rsum_of_netGain_and_snd_le` |
| Sec. 2, Def. 2.5 (`\sim`) & Thm. 2.6 (``) (lines 240–250) | `ReactionSum.lean` | `ReactionEquiv`, `reactionSetoid`, `ReactionQuotient`, `instAddCommGroupReactionQuotient`, `reactionQuotientAddEquiv` |
| Sec. 2, Prop. 2.7 (``) & sharpness (lines 255–276) | `ReactionSum.lean` | `rsum_right_cancel_of_coordStrictLt`, `rsum_left_cancel_of_coordStrictLt`, `erratum_exists_rsum_left_not_cancel_of_coordStrictLt`, `exists_rsum_right_not_cancel_of_le`, `exists_rsum_left_not_cancel_of_le` |
| Sec. 2, Finite sums, inverses & Cor. 2.8 (``) (lines 281–305) | `Algebra.lean` | `rsumList`, `rsumFin`, `rinv`, `rsum_rinv_self`, `rinv_rsum_self`, `forall_rsum_eq_diag_fst_iff_inf_eq_zero`, `eq_rinv_iff_mutual_rsum_eq_diag`, `isGreatest_rsum_eq_diag_fst`, `erratum_exists_rsum_eq_diag_ne_rinv`, `rinv_rsumList`, `rinv_rsumFin`, `netGain_rsumList`, `netGain_rsumFin`, `rsumList_fst_le_iff`, `rsumFin_fst_le_iff` |
| Sec. 2, Closures, Def. 2.9 (``) & Lemma 2.10 (lines 309–334) | `Algebra.lean` | `IsRsumClosed`, `rcl`, `isRsumClosed_rcl`, `rcl_subset_of_isRsumClosed`, `IsReversibleIn`, `IsReversibleSet`, `IsChainReactionSeq`, `IsWeaklyReversibleIn`, `IsWeaklyReversibleSet`, `IsEssentialSet`, `IsReversibleSet.isWeaklyReversibleSet`, `IsWeaklyReversibleSet.isEssentialSet`, `exists_isWeaklyReversibleSet_not_isReversibleSet`, `exists_isEssentialSet_not_isWeaklyReversibleSet` |
| Sec. 3, RNs, Ex. 3.1 (``) & Cor. 3.2 (``) (lines 338–388) | `Reachability.lean` | `IsReactionNetwork`, `speciesVec`, `eq_sum_speciesVec`, `twoSubstrateMM`, `isReactionNetwork_twoSubstrateMM`, `twoSubstrateMM_forward_rsumList`, `isActiveSeqOn_iff_rsumList_fst_le`, `isActiveFinSeqOn_iff_rsumFin_fst_le` |
| Sec. 3, Lemma 3.3 (``), Cor. 3.4, Thm. 3.5 & Prop. 3.6 (``) (lines 391–442) | `Reachability.lean` | `LeadsTo`, `leadsTo_iff_exists_mem_rcl`, `leadsTo_iff_exists_mem_rcl_le_and_equiv`, `reachableStates`, `reachableStates_eq_of_rcl_eq`, `exists_isReactionNetwork_reachableStates_eq_and_rcl_ne`, `HasCatalyticSpecies`, `HasNoCatalyticSpecies`, `rcl_eq_iff_forall_reachableStates_eq`, `isEssentialSet_iff_leadsTo_symm`, `isEssentialSet_iff_rinv_image_rcl_eq` |
| Sec. 3, Semilinear examples, Lemma 3.7 (``) & Cor. 3.8 (lines 444–490) | `Semilinear.lean` | `isLinearSet_image_toIntPairHom_iff`, `isSemilinearSet_image_toIntPairHom_iff`, `birthDeathRN`, `isLinearSet_rcl_birthDeathRN`, `twoSpeciesSwapRN`, `rcl_twoSpeciesSwapRN`, `isLinearSet_rcl_twoSpeciesSwapRN`, `not_rcl_twoSpeciesSwapRN_subset_closure`, `fstSlice`, `fstSlice_eq_empty_or_isSemilinearSet`, `hopcroftPansiotRN`, `hopcroftPansiotExtRN`, `not_isSemilinearSet_reachableStates_hopcroftPansiotRN`, `not_isSemilinearSet_rcl_hopcroftPansiotExtRN`, `exists_isReactionNetwork_not_isSemilinearSet_rcl` |
| Sec. 4, Def. 4.2 (``), Lemma 4.5 (``) & trivial cases (lines 523–626) | `Elimination.lean` | `reactantTouching`, `productTouching`, `nonTouching`, `IsEliminable`, `contractedReactions`, `reducedRN`, `nonTouchingReactionEquiv_rsum`, `mem_productTouching_diff_and_take_of_notMem_reactantTouching`, `getLast_and_drop_mem_reactantTouching_diff_of_mem_nonTouching`, `isEliminable_of_diff_eq_empty`, `isEliminable_empty_empty`, `isEliminable_univ_of_no_inflow`, `forall_isEliminable_univ_iff_no_inflow`, `erratum_not_isEliminable_univ_of_inflow` |
| Sec. 4, Ex. 4.1 (``), Ex. 4.3, Ex. 4.4 & Ex. 4.8 (``) (lines 501–518, 561–586, 665–670) | `EliminationExamples.lean` | `geneProteinRN`, `geneProteinRN_notMem_reactantTouching_cases`, `isEliminable_geneProteinRN`, `reducedRN_geneProteinRN`, `infinite_reducedRN_geneProteinRN`, `erratum_geneProteinRN_zero_burst_notMem`, `not_isEliminable_geneProteinRN_only_prod`, `reducedRN_geneProteinRN_only_deact`, `geneMrnaProteinRN`, `isEliminable_geneMrnaProteinRN`, `reducedRN_geneMrnaProteinRN`, `erratum_geneMrnaProteinRN_zero_burst_notMem`, `isEliminable_twoSubstrateMM_eq`, `reducedRN_twoSubstrateMM_eq`, `isEliminable_twoSubstrateMM_ea_eq`, `reducedRN_twoSubstrateMM_ea_eq` |
| Sec. 4, Def. 4.7 & Lemma 4.9 (``) (lines 654–689) | `Elimination.lean` | `HasAtMostOneUnitIn`, `IsNonInteracting`, `IsIntermediate`, `IsNonInteracting.mem_diff_and_support_chain_of_notMem_reactantTouching`, `IsNonInteracting.rsum_notMem_reactantTouching_of_support_chain`, `IsNonInteracting.rsum_mem_nonTouching_of_support_chain`, `IsNonInteracting.rsum_notMem_reactantTouching_iff`, `IsNonInteracting.rsum_mem_nonTouching_iff` |
| Sec. 4, Prop. 4.6, union sharpness & Prop. 4.10 (``) (lines 631–649, 694–727) | `IteratedElimination.lean` | `IsEliminable.union_of_disjoint_touching`, `exists_isEliminable_not_isEliminable_union_fast`, `exists_disjoint_isEliminable_not_isEliminable_union`, `IsNonInteracting.isEliminable_union` |
| Sec. 5, Thm. 5.1 (``, ``–``) (lines 735–781) | `ReducedReversibility.lean` | `rinvSet`, `IsBalancedFastSet`, `isBalancedFastSet_of_isReversibleSet_union`, `IsNonInteracting.isReversibleSet_contractedReactions`, `IsNonInteracting.isReversibleSet_reducedRN`, `IsNonInteracting.isWeaklyReversibleSet_reducedRN_of_nonTouching`, `IsNonInteracting.isWeaklyReversibleSet_reducedRN`, `erratum_exists_not_isWeaklyReversibleSet_reducedRN_of_subset_rcl` |
| Sec. 5, Ex. 5.2 (``), Ex. 5.3 (``), Ex. 5.4 & Ex. 5.5 (``) (lines 783–829) | `ReversibilityExamples.lean` | `threeCycleRN`, `reducedRN_threeCycleRN`, `not_isBalancedFastSet_threeCycleRN`, `fourStepCycleRN`, `reducedRN_fourStepCycleRN`, `not_exists_isEssentialSet_union_fourStepCycleRN`, `not_exists_isWeaklyReversibleSet_union_fourStepCycleRN`, `weakRevSixStepRN`, `not_isWeaklyReversibleSet_reducedRN_weakRevSixStepRN`, `interactingPairRN`, `isBalancedFastSet_interactingPairRN`, `not_isWeaklyReversibleSet_reducedRN_interactingPairRN` |
| Sec. 5, Thm. 5.6 (``, ``, ``) & non-interacting counterexample (lines 832–885) | `ReducedReachability.lean` | `LeadsTo.of_reducedRN`, `reachableStates_reducedRN_subset`, `IsIntermediate.exists_mem_rcl_reducedRN_le_and_equiv`, `IsIntermediate.leadsTo_reducedRN`, `IsIntermediate.leadsTo_reducedRN_iff`, `nonInteractingReachRN`, `leadsTo_nonInteractingReachRN`, `not_leadsTo_reducedRN_nonInteractingReachRN`, `exists_isNonInteracting_leadsTo_and_not_leadsTo_reducedRN` |

## Module Breakdown

| Module | Lines | Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_2105_04353/ReactionSum.lean` | 658 | Binary reaction sums, monoid, net gain, quotient group, strict cancellation |
| `Papers/arxiv_2105_04353/Algebra.lean` | 902 | Finite sequence sums, reaction inverses, closures, reversibility hierarchy |
| `Papers/arxiv_2105_04353/Reachability.lean` | 949 | Reaction networks, stochastic intensities, reachability, catalytic rigidity, essentiality |
| `Papers/arxiv_2105_04353/Semilinear.lean` | 1,192 | Linear/semilinear closures, reactant slices, Hopcroft–Pansiot non-semilinearity |
| `Papers/arxiv_2105_04353/Elimination.lean` | 1,010 | Eliminable species, reduced reaction networks, non-interacting & intermediate species |
| `Papers/arxiv_2105_04353/EliminationExamples.lean` | 1,278 | Single-gene, gene-expression burst, and Michaelis–Menten reductions |
| `Papers/arxiv_2105_04353/IteratedElimination.lean` | 1,140 | Disjoint-touching union criterion, sharpness witnesses, iterated elimination |
| `Papers/arxiv_2105_04353/ReducedReversibility.lean` | 597 | Setwise reaction inversion, fast-set balance, reduced reversibility & weak reversibility |
| `Papers/arxiv_2105_04353/ReversibilityExamples.lean` | 1,068 | Four Section 5 examples on non-necessity and hypothesis sharpness |
| `Papers/arxiv_2105_04353/ReducedReachability.lean` | 765 | Original vs. reduced reachability for intermediate species & 6-species counterexample |
| `Papers/arxiv_2105_04353.lean` | 87 | Umbrella module exporting all ten modules |
