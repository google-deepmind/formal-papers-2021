# Formalization of *Constructive Strong Regularity and the extension property of a compactification* (`arXiv:2105.07457v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of Giovanni Curi, *Constructive Strong Regularity and the extension property of a compactification*.

## Formalization Notes

Documenting mathematical statement and proof-step discrepancies found while formalizing `main.tex` (`arXiv:2105.07457v2`).

### 1. Unanchored Chain-Refinement Condition in the Proof of Proposition 3.2

- **Source location**: Section 3, `main.tex` (`arXiv:2105.07457v2`), lines 404–412 and 449–450, inside the proof of Proposition 3.2.
- **Summary of discrepancy**:
  - The proof defines $S$ as the collection of finite sets $\{x_0, \dots, x_n\}$ with $n > 0$ and $x_i \prec_0 x_{i+1}$, and defines the refinement relation $R(\{x_0, \dots, x_n\}, \{y_0, \dots, y_m\})$ by requiring $x_0 = y_0$, $x_n = y_m$, $\{x_0, \dots, x_n\} \subseteq \{y_0, \dots, y_m\}$, and
    $$(\forall k < n)(\exists k' < m)\ x_k \prec_0 y_{k'} \prec_0 x_{k+1}.$$
    It then applies the Relation Reflection Scheme to obtain $S_0 \subseteq S$ with $(c, b) \in S_0$ and $\forall l_1 \in S_0,\, \exists l_2 \in S_0,\, R(l_1, l_2)$, and asserts (line 450) that the induced relation
    $$R'(u, v) \iff (\exists \{x_0, \dots, x_n\} \in S_0)(\exists i)(\exists j > i)\ x_i = u \ \& \ x_j = v$$
    is interpolative.
  - Literally as written, the index $k'$ in $y_{k'}$ is not constrained to lie strictly between the indices of $x_k$ and $x_{k+1}$ in an order-preserving embedding of the sequence, and the endpoints/chains are written as unordered sets rather than ordered sequences. In particular, on a chain $[x_0, x_1]$ where $x_0$ is complemented (e.g. $x_0 = \bot$, so $x_0 \prec_0 x_0$), taking $y = [x_0, x_1]$ and $k' = 0 < 1$ satisfies $x_0 \prec_0 y_0 \prec_0 x_1$ and all remaining conjuncts of $R([x_0, x_1], [x_0, x_1])$. Hence the singleton family $S_0 = \{[\bot, \top]\}$ satisfies $\forall l_1 \in S_0,\, \exists l_2 \in S_0,\, R(l_1, l_2)$, yet $R'(\bot, \top)$ holds with no intermediate element $z$ satisfying $R'(\bot, z)$ and $R'(z, \top)$.
- **Lean counterexample**:
  - `Papers.arxiv_2105_07457.Order.not_isInterpolative_curiLiteralRefinement_bool` in [`InterpolativeRelation.lean`](Papers/arxiv_2105_07457/InterpolativeRelation.lean) constructs this counterexample on the compact, regular, strongly regular frame `Bool`, proving that `S₀ = {[false, true]}` satisfies `∀ l₁ ∈ S₀, ∃ l₂ ∈ S₀, R_lit l₁ l₂` under the literal condition while `¬ IsInterpolative R'`.
- **Amended formalization**:
  - `Papers.arxiv_2105_07457.Order.exists_isStronglyRegularBasis_of_isStronglyRegular` in [`InterpolativeRelation.lean`](Papers/arxiv_2105_07457/InterpolativeRelation.lean) repairs the construction by representing chains as ordered `List L` sequences and defining refinement via iterated midpoint insertion (`refineList`) with a strictly monotone index embedding `φ : Fin l₁.length → Fin l₂.length` satisfying `l₂[φ i] = l₁[i]` and `φ k < j < φ (k + 1)` (yielding `StrongRatherBelow L l₁[k] l₂[j]` and `StrongRatherBelow L l₂[j] l₁[k + 1]`), which establishes `IsInterpolative R'` and proves Proposition 3.2 in full generality.

## Source & Attribution

- **Title**: *Constructive Strong Regularity and the extension property of a compactification*
- **Author**: Giovanni Curi
- **Retained Copyright Notice**: Copyright © 2021–2023 Giovanni Curi (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [arXiv:2105.07457v2](https://arxiv.org/abs/2105.07457v2) (`main.tex` and `SOURCE_LICENSE.txt`); published in *Annals of Pure and Applied Logic* (2023), DOI: <https://doi.org/10.1016/j.apal.2022.103154>
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Both the source paper and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2105_07457.lean`, `Papers/arxiv_2105_07457/*.lean`, and `README.md`) is an AI-generated adaptation translated from the source LaTeX manuscript, formalizing definitions, lemmas, propositions, theorems, and corollaries on canonical Lean/Mathlib frame, order, topology, and set-theory types, and repairing the Section 3 chain-refinement proof step noted in [Formalization Notes](#formalization-notes).
- **Non-Endorsement Notice**: No endorsement by or affiliation with Giovanni Curi or the copyright holders is implied.

## Coverage & Notes

- **Coverage**: All formalizable definitions, lemmas, propositions, theorems, and corollaries in Sections 1–4 and the Appendix of the compiled manuscript (`main.tex`, lines 1–1109 before `\end{document}`) are formalized with zero `sorry`s inside `namespace Papers.arxiv_2105_07457`:
  - Constructive Set Theory (`CZF⁻`, `CZF`, `wREA`, `RRS-⋃REA`), Aczel's Class Inductive Definition Theorem (Theorem 6.1), the Bounded Induction Scheme (Theorem 6.2), the Set Coinduction Theorem (Theorem 6.3), set-existence of the largest interpolative subrelation (Lemma 1.1), and concrete `ZFSet` models via regular uncountable hereditary stages `ZFSet.hereditarilyLt κ`.
  - Basis-level continuous maps, density/uniqueness (Lemma 2.1), scales, complete regularity (including Lemma 2.2), strong regularity (including Lemma 3.1), strongly regular bases (Proposition 3.2), sub-pcd-lattices `B^*`, and compact regular sublattice interpolation (Lemma 3.3).
  - Strong inclusions (Lemma 4.1, Lemma 4.4, Lemma 4.7), round ideals (Lemma 4.2), compactifications, hereditary strong regularity, the extension and representation theorems (Theorem 4.3, Proposition 4.5, Theorem 4.6, Theorem 4.8), basis independence of `\mathcal{C}_k`, and the characterization `k₁ ≤ k₂ ↔ \mathcal{C}_{k₁} ⊆ \mathcal{C}_{k₂}` (Corollary 4.9).
- **Boundaries & generalizations**:
  - Section 5 open questions and the concluding Appendix paragraph (lines 997–999, citing external realizability independence results) are metatheoretic remarks outside the formal scope.
  - The equivalence between constructive strong regularity and complete regularity (`Witnesses.lean`, matching Section 3 lines 346, 366 and Section 5 line 845) relies on `Classical.choice` in Lean (mirroring the source paper's use of dependent choice).
  - Lemma 4.7 (`Papers.arxiv_2105_07457.Order.StrongInclusion.ofSingleMap_iff`) is proved via a three-step interpolation on `B_M` without needing the paper's `*-preservation` hypothesis on `f⁻`.
  - One Section 3 proof-step discrepancy in Proposition 3.2 (lines 404–412, 449–450) is documented with a compiling Lean counterexample and adjusted formulation in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source Section / Labels | Lean Module | Key Declarations (`Papers.arxiv_2105_07457.*`) |
|:--- |:--- |:--- |
| Section 2 (Lemma 2.1, Lemma 2.2, scales, completely regular bases) | [`BaseMaps.lean`](Papers/arxiv_2105_07457/BaseMaps.lean) | `FormalTopology.BasisContinuousMap`, `FormalTopology.frameHomEquivBasisContinuousMap`, `FrameHom.IsDense`, `FrameHom.IsDenseEmbedding`, `FrameHom.injective_of_isDense_of_isCompact_of_isRegular`, `FrameHom.eq_of_comp_eq_of_isDense_of_isRegular`, `Order.FrameScale`, `Order.ReallyInside`, `Order.exists_isCompletelyRegularBasis_of_isCompletelyRegularOnBasis` |
| Section 1 (Lemma 1.1) & Section 3 (Lemma 3.1, Proposition 3.2, `B^*`, Lemma 3.3) | [`InterpolativeRelation.lean`](Papers/arxiv_2105_07457/InterpolativeRelation.lean) | `Order.IsInterpolative`, `Order.largestInterpolative`, `Order.StrongRatherBelow`, `Order.IsStronglyRegular`, `Order.IsStronglyRegularBasis`, `Order.exists_isStronglyRegularBasis_of_isStronglyRegular`, `Order.PcdLattice`, `Order.SubpcdLattice`, `Order.exists_finset_ratherBelow_chain_of_ratherBelow_sSup`, `Order.not_isInterpolative_curiLiteralRefinement_bool` |
| Section 1 & Appendix: $\Delta_0$ syntax, $\mathrm{CZF}^-$/$\mathrm{CZF}$ axioms, internal operations | [`CZFAxioms.lean`](Papers/arxiv_2105_07457/CZFAxioms.lean) | `SetTheory.Delta0Formula`, `SetTheory.ModelsCZFMinus`, `SetTheory.ModelsCZF`, `SetTheory.czfRestrictedSep`, `SetTheory.czfImage`, `SetTheory.czfFunSpace`, `SetTheory.IsSetFunction` |
| Section 1 & Appendix (Theorem 6.1, Theorem 6.2, Theorem 6.3, Lemma 1.1), `ZFSet` realizations | [`CZF.lean`](Papers/arxiv_2105_07457/CZF.lean) | `SetTheory.ModelsCZFMinus.exists_least_indClosed`, `SetTheory.ModelsCZF.indClass_isSet_of_isBounded`, `SetTheory.ModelsCZF.powFinSet_isSet`, `SetTheory.ModelsCZF.coindClass_isSet_of_rrsUnionREA`, `SetTheory.ModelsCZF.largestInterpolative_isSet_of_rrsUnionREA`, `ZFSet.modelsCZF_univ`, `ZFSet.modelsRRSUnionREA_univ` |
| Section 4: strong inclusions (Lemma 4.1, Lemma 4.4, Lemma 4.7), round ideals (Lemma 4.2), `\overline{\lhd}` | [`StrongInclusion.lean`](Papers/arxiv_2105_07457/StrongInclusion.lean) | `Order.IsStrongInclusion`, `Order.StrongInclusion`, `Order.StrongInclusionGen`, `Order.StrongInclusion.inductive`, `Order.RoundIdeal`, `Order.RoundIdeal.isRegularFrame`, `Order.RoundIdeal.orderIsoOfIsCompactOfIsRegular`, `Order.StrongInclusion.ofFamily`, `Order.StrongInclusion.ofSingleMap_iff`, `Order.StrongInclusion.extension`, `Order.StrongInclusion.isFiner_iff_ratherBelow_map_le_extRel` |
| Section 4: compactifications, hereditary strong regularity, Theorem 4.3, Proposition 4.5, Theorem 4.6, Theorem 4.8, Corollary 4.9 | [`Compactification.lean`](Papers/arxiv_2105_07457/Compactification.lean) | `Order.FrameCompactification`, `Order.IsStronglyRegularBasis.of_surjective_frameHom`, `Order.RoundIdeal.existsUnique_factor_of_isFiner`, `Order.RoundIdeal.gammaComp`, `Order.RoundIdeal.extension_of_family`, `Order.RoundIdeal.gammaExt`, `Order.FrameCompactification.isomRoundIdeal`, `Order.FrameCompactification.Extendable`, `Order.FrameCompactification.extendable_iff_of_subpcdLattice_base`, `Order.FrameCompactification.le_iff_extendable_subset` |
| Section 3/5 DC bridge & non-compact non-Boolean `Opens ℝ` / `ZFSet` witnesses | [`Witnesses.lean`](Papers/arxiv_2105_07457/Witnesses.lean) | `Order.StrongRatherBelow.reallyInside`, `Order.isStronglyRegular_iff_isCompletelyRegularOnBasis`, `TopologicalSpace.HausdorffCompactification.toFrameCompactification`, `Order.onePointReal_lt_freudenthalReal_frameCompactification`, `Order.extendable_onePointReal_ssubset_freudenthalReal`, `Order.gammaExt_opens_real_witness`, `SetTheory.zfset_largestInterpolative_witness` |
