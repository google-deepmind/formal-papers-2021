# Interval Chains and Completeness in Ultrapowers of Ordered Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zoltán Boros and Péter Tóth, *"Interval chains and completeness in ultrapowers of ordered sets"* (`arXiv:2109.09457v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Interval chains and completeness in ultrapowers of ordered sets*
- **Author(s)**: Zoltán Boros, Péter Tóth
- **Copyright**: Copyright © 2021 Zoltán Boros, Péter Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09457 (`arXiv:2109.09457v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For a nonempty linearly ordered set $T$ and a free (nonprincipal) ultrafilter $\mathcal{U}$ on $\mathbb{N}$ (modeled via Mathlib's `Ultrafilter ℕ` satisfying `(U : Filter ℕ) ≤ Filter.cofinite`), the ultrapower $T^\ast$ is realized on the canonical germ quotient `Filter.Germ (U : Filter ℕ) T`.

The formalization covers all definitions, propositions, lemmas, and theorems in Sections 2 and 3 of `arXiv:2109.09457v1` under standard Lean axioms:

1. **Order-theoretic completeness and interval-chain properties (`OrderProperties.lean`)**: order completeness (`IsOrderComplete`), its dual greatest-lower-bound characterization (`isOrderComplete_iff_forall_isGLB`), equivalence with `ConditionallyCompleteLinearOrder` on nonempty linear orders (`nonempty_conditionallyCompleteLinearOrder_iff`), finite completeness (`isOrderComplete_of_finite`), Cantor's nested-closed-interval property (`HasCantorProperty`), open completeness (`IsOpenComplete`), and equivalence of everywhere density with Mathlib's `DenselyOrdered` (`denselyOrdered_iff_everywhereDense`).
2. **Free ultrafilters and ordered ultrapowers (`Ultrapower.lean`)**: equivalence between the paper's free ultrafilter axioms on infinite sets and Mathlib's `Ultrafilter` / `Filter.cofinite` (`IsFreeUltrafilter`, `isFreeUltrafilter_iff_le_cofinite`, `isFreeUltrafilter_iff_isPaperUltrafilterOn`), existence of a free ultrafilter containing a given infinite subset via the Fréchet filter extension (`exists_freeUltrafilter_mem` and `exists_freeUltrafilter_nat`), and the linear order on `Filter.Germ (U : Filter α) T` (`germLinearOrder`, `instLinearOrderGerm`) together with the canonical constant embedding (`germConstOrderEmbedding`) and order-dual isomorphism (`germOrderDualOrderIso`).
3. **Cantor's property and open completeness of $T^\ast$ (`CantorProperty.lean`)**: proof that $T^\ast$ always satisfies Cantor's property (`hasCantorProperty_germ`, `cantor_intersection_nonempty_germ`) via the truncated diagonal index $\alpha_n$ (`alphaIndex`), and equivalence between $T$ being densely ordered and $T^\ast$ being open complete (`denselyOrdered_iff_isOpenComplete_germ`, `denselyOrdered_iff_open_interval_chain_germ`).
4. **Completeness characterization of $T^\ast$ (`Completeness.lean`)**: finite-cover ultrafilter partition lemma (`ultrafilter_mem_of_iUnion_eq_univ`, `ultrafilter_mem_of_biUnion_Icc_eq_univ`), Newman–Parsons monotone subsequence extraction (`exists_strictMono_or_strictAnti_subseq_of_injective`), non-completeness of $T^\ast$ when $T$ admits a strictly increasing (`not_isOrderComplete_germ_of_strictMono`) or strictly decreasing (`not_isOrderComplete_germ_of_strictAnti`) sequence, surjectivity of constant germs when $T$ is finite (`surjective_germ_const_of_finite`), and the full equivalence `IsOrderComplete (Filter.Germ (U : Filter ℕ) T) ↔ Finite T` (`isOrderComplete_germ_iff_finite`).

## Module Map

| Source Reference (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Definitions 1–4 (``, ``, ``) | `Papers.arxiv_2109_09457.OrderProperties` | `IsOrderComplete`, `isOrderComplete_iff_forall_isGLB`, `HasCantorProperty`, `IsOpenComplete`, `denselyOrdered_iff_everywhereDense` |
| Section 3.1–3.2, Definition 5, Theorem 1 (``, ``), Proposition 1 | `Papers.arxiv_2109_09457.Ultrapower` | `IsFreeUltrafilter`, `exists_freeUltrafilter_mem`, `exists_freeUltrafilter_nat`, `germLinearOrder`, `germConstOrderEmbedding` |
| Section 3.3, Theorem 2 (``), Remark 2 (``), Theorem 3 | `Papers.arxiv_2109_09457.CantorProperty` | `alphaIndex`, `hasCantorProperty_germ`, `cantor_intersection_nonempty_germ`, `denselyOrdered_iff_isOpenComplete_germ` |
| Section 3.4, Lemma 1 (``), Theorem 4, Section 1 corollary | `Papers.arxiv_2109_09457.Completeness` | `ultrafilter_mem_of_iUnion_eq_univ`, `exists_strictMono_or_strictAnti_subseq_of_injective`, `isOrderComplete_germ_iff_finite`, `exists_cantor_not_complete_ultrapower` |
| Root umbrella | `Papers.arxiv_2109_09457` | Re-exports all four modules |
