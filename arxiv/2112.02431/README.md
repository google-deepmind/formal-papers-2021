# Ideals of General Linear Lie Algebras of Infinite-Dimensional Vector Spaces (`arxiv-2112.02431`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the classification of Lie ideals of
$\mathfrak{gl}(V) = \mathrm{End}_{\mathbb{F}}(V)^{(-)}$ for an infinite-dimensional vector space
$V$ over a field $\mathbb{F}$ of characteristic $\neq 2$, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Ideals of general linear Lie algebras of infinite-dimensional vector spaces*
- **Authors**: Oksana Bezushchak, Waldemar Hołubowski, and Bogdana Oliynyk
- **Publication**: *Proceedings of the American Mathematical Society* (2022),
  https://doi.org/10.1090/proc/16162
- **Preprint**: `arXiv:2112.02431v1` (https://arxiv.org/abs/2112.02431v1, submitted 2021-12-04;
  staged LaTeX source in `main.tex` matching the published text)
- **Copyright**: Copyright © 2021–2022 Oksana Bezushchak, Waldemar Hołubowski, and Bogdana Oliynyk,
  retained under the Creative Commons license below.
- **Source license**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of warranties**: The source preprint is provided without warranties as set out in
  Section 5 of CC BY 4.0.
- **Adaptation notice**: The Lean 4 modules in `Papers/arxiv_2112_02431.lean` and
  `Papers/arxiv_2112_02431/*.lean`, together with `README.md`, are an AI-generated
  formalization adapted from the source preprint above.
- **Non-endorsement**: No endorsement by the authors or the journal is implied.

## Scope

- **Scope**: Complete formalization of every mathematical definition, lemma, proposition, theorem,
  and remark in `main.tex`, including all cited prerequisites
  (Jacobson's ideal classification for $\mathrm{End}_D(V)$, perfection of $\mathfrak{gl}(V)$,
  Alahmadi–Alsulami's ideal containment lemma, and Herstein's abelian Lie ideal lemma).

## Module Overview

All declarations are defined inside `namespace Papers.arxiv_2112_02431`.

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2112_02431.lean` | Public re-export umbrella for the formalization. |
| `Papers/arxiv_2112_02431/AssociativeIdeals.lean` | `TwoSidedIdeal.toLieIdeal`, rank-bounded ideals $I_\alpha$ (`Module.End.rankLtIdeal`, `Module.End.rankLtLieIdeal`), scalar center `Module.End.scalarLieIdeal`, Jacobson's classification of two-sided ideals of `Module.End D V`, perfection of $\mathfrak{gl}(V)$ via two-commutator decompositions, Alahmadi–Alsulami's lemma, and Herstein's abelian Lie ideal lemma. |
| `Papers/arxiv_2112_02431/FiniteRankTrace.lean` | Canonical trace functional `Module.End.finiteRankTrace` on `Module.End.finiteRankSubmodule`, ambient-subspace invariance, cyclic invariance, commutator-span characterization of traceless finite-rank operators over arbitrary fields, `[I_{ℵ₀}, gl(V)] = [I_{ℵ₀}, I_{ℵ₀}]`, and codimension `1` of `ker (finiteRankTrace F V)` in `finiteRankSubmodule F V`. |
| `Papers/arxiv_2112_02431/QuotientCenter.lean` | Primality of `Module.End.rankLtIdeal` and `Module.End D V ⧸ Module.End.rankLtIdeal D V α hα`, kernel and disjoint-subspace rank bounds for central elements modulo $I_\alpha$, and characterization of the center of $\mathrm{End}_F(V) / I_\alpha$. |
| `Papers/arxiv_2112_02431/CommutatorIdeals.lean` | Perfection `[I_α, I_α] = I_α` for $\alpha > \aleph_0$, codimension `1` of `[I_{ℵ₀}, gl(V)]` in $I_{\aleph_0}$, direct-sum splitting and codimension `2` of `[I_{ℵ₀}, gl(V)]` in $\mathbb{F} \cdot \mathrm{Id}_V + I_{\aleph_0}$, Lie-ideal closure of intermediate subspaces, and infinitude of family (3) over infinite fields. |
| `Papers/arxiv_2112_02431/IdealClassification.lean` | Main Lie ideal classification theorem (`Module.End.lieIdeal_classification` and its iff forms), countable-dimensional specialization, strict lattice separations across all classified families, concrete witnesses on `ℕ →₀ ℚ` and `(ℕ → Bool) →₀ ℚ`, and characteristic-`2` sharpness of Herstein's lemma. |

## Source-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2112_02431`.

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Introduction (line 84): rank-bounded ideals $I_\alpha$, $I_{\aleph_0}$, and scalar ideal $\mathbb{F} \cdot \mathrm{Id}_V$ | `AssociativeIdeals.lean` | `Module.End.rankLtIdeal`, `Module.End.rankLtIdeal_aleph0_eq_finiteRankIdeal`, `Module.End.rankLtLieIdeal`, `Module.End.scalarLieIdeal`, `Module.End.scalarLieIdeal_eq_center` |
| Introduction (line 88): Jacobson's classification of two-sided ideals of $\mathrm{End}_{\mathbb{F}}(V)$ | `AssociativeIdeals.lean` | `Module.End.mem_twoSidedIdeal_of_rank_range_le`, `Module.End.finiteRankIdeal_le_of_ne_bot`, `Module.End.twoSidedIdeal_eq_bot_or_eq_rankLtIdeal_or_eq_top` |
| Introduction, Theorem 1 (lines 95–108) & proof (lines 294–311): classification of Lie ideals of $\mathfrak{gl}(V)$ | `IdealClassification.lean` | `Module.End.lieIdeal_classification`, `Module.End.lieIdeal_classification_iff`, `Module.End.forall_lie_mem_iff_classification`, `Module.End.exists_strictly_intermediate_familyThree_nat_finsupp_rat`, `Module.End.exists_uncountable_rankLtLieIdeal_chain` |
| Introduction (line 110): codimension `2` of $[I_{\aleph_0}, \mathfrak{gl}(V)]$ in $\mathbb{F} \cdot \mathrm{Id}_V + I_{\aleph_0}$ and infinitude of family (3) for infinite $\mathbb{F}$ | `CommutatorIdeals.lean` | `Module.End.quotientScalarSupFiniteRankEquiv`, `Module.End.finrank_quotient_scalarSupFiniteRank`, `Module.End.rank_quotient_scalarSupFiniteRank`, `Module.End.lieIdealOfBetweenBracketAndScalarSup`, `Module.End.infinite_familyThree_of_infinite` |
| Introduction (line 115): perfection $\mathfrak{gl}(V) = [\mathfrak{gl}(V), \mathfrak{gl}(V)]$ | `AssociativeIdeals.lean` | `Module.End.exists_eq_lie_add_lie_of_not_finite`, `Module.End.lie_top_top_eq_top` |
| Section 1, Lemma 1 (lines 128–131): Alahmadi–Alsulami ideal containment $[\mathrm{id}_A([U, U]), A] \subseteq U$ | `AssociativeIdeals.lean` | `LieIdeal.bracket_twoSidedIdealSpan_bracket_le` |
| Section 1, Lemma 2 (lines 136–138): Herstein's lemma on abelian Lie ideals in prime algebras ($\mathrm{char}(\mathbb{F}) \neq 2$) and char-`2` sharpness | `AssociativeIdeals.lean`, `IdealClassification.lean` | `LieIdeal.le_center_of_bracket_eq_bot`, `LieIdeal.le_subalgebraCenter_of_bracket_eq_bot`, `LieIdeal.exists_abelian_not_subset_center_zmod_two` |
| Section 1, Lemma 3 (lines 142–150): primality of $\mathrm{End}_{\mathbb{F}}(V) / I_\alpha$ | `QuotientCenter.lean` | `Module.End.isPrime_rankLtIdeal`, `Module.End.isPrimeRing_quotient_rankLtIdeal` |
| Section 1, Proposition 1 (lines 153–155 & 197–233): center of $\mathrm{End}_{\mathbb{F}}(V) / I_\alpha$ | `QuotientCenter.lean` | `Module.End.exists_sub_smul_id_mem_rankLtIdeal_of_commutator_mem`, `Module.End.mem_center_quotient_rankLtIdeal_iff`, `Module.End.center_quotient_rankLtIdeal_eq_image`, `Module.End.subalgebraCenter_quotient_rankLtIdeal_eq_bot` |
| Section 1, Lemma 4 (lines 159–183): $\dim_{\mathbb{F}} \ker z < \alpha$ | `QuotientCenter.lean` | `Module.End.rank_ker_lt_of_commutator_mem_rankLtIdeal` |
| Section 1, Lemma 5 (lines 185–195): $W \cap z(W) = (0) \implies \dim_{\mathbb{F}} W < \alpha$ | `QuotientCenter.lean` | `Module.End.rank_lt_of_disjoint_map_of_commutator_mem_rankLtIdeal` |
| Section 1, Lemma 6, part (1) (lines 237–247): $I_\alpha = [I_\alpha, I_\alpha]$ for $\aleph_0 < \alpha \le \dim_{\mathbb{F}} V$ | `CommutatorIdeals.lean` | `Module.End.bracket_rankLtLieIdeal_self_eq_self`, `Module.End.bracket_rankLtLieIdeal_top_eq_self` |
| Section 1, Lemma 6, part (2) (lines 239 & 249–292): canonical trace on $I_{\aleph_0}$, $[I_{\aleph_0}, \mathfrak{gl}(V)] = [I_{\aleph_0}, I_{\aleph_0}]$, and codimension `1` in $I_{\aleph_0}$ | `FiniteRankTrace.lean`, `CommutatorIdeals.lean` | `Module.End.finiteRankTrace`, `Module.End.finiteRankTrace_eq_trace_restrict`, `Module.End.finiteRankTrace_comp_comm`, `Module.End.finiteRankTrace_lie_eq_zero`, `Module.End.finiteRankTrace_eq_zero_iff_mem_span_commutators`, `Module.End.bracket_finiteRankLieIdeal_top_eq_self`, `Module.End.finrank_quotient_bracket_finiteRankLieIdeal`, `Module.End.rank_quotient_bracket_finiteRankLieIdeal` |
| Section 1, closing remark (line 313): coincidence with the countable-dimensional classification when $\dim_{\mathbb{F}} V = \aleph_0$ | `IdealClassification.lean` | `Module.End.lieIdeal_classification_of_rank_eq_aleph0` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2112_02431
```
