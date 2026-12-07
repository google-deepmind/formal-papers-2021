# Formalization of *On category of Lie algebras* (`arXiv:2107.11753v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following compiled statements in P G Romeo and Arjun S N, *On category of Lie algebras*
(`arXiv:2107.11753v1`, `Category_of_Lie_algebras_24th_July.tex`) require mathematical
refinement when formalized literally on their stated carriers. Each item below is accompanied by a
compiling counterexample under the paper's standing assumptions together with the repaired
statement formalized in `Papers.arxiv_2107_11753`.

1. **Corollary 1 (`Category_of_Lie_algebras_24th_July.tex`, lines 391–411): Fullness of $T : L_{\mathbb{F}G} \to \mathcal{C}_{PLG}$.**
   - *Source statement*: Section 3 (line 247) defines a *Plesken Lie algebra homomorphism* between
     $\mathcal{L}(G)$ and $\mathcal{L}(H)$ as any $\mathbb{F}$-linear map preserving the Lie
     bracket, and Section 4 (line 312) defines $\mathcal{C}_{PLG}$ as the category whose objects
     are Plesken Lie algebras $\mathcal{L}(G)$ and whose morphisms are Plesken Lie algebra
     homomorphisms. Corollary 1 then asserts that $T : L_{\mathbb{F}G} \to \mathcal{C}_{PLG}$ is a
     full functor, writing every morphism in $\hom(TL_{\mathbb{F}G_i}, TL_{\mathbb{F}G_j})$ in the
     form $\hat{f}$ for a group homomorphism $f : G_i \to G_j$.
   - *Counterexamples*: In `Papers.arxiv_2107_11753.not_full_groupAlgebraToPleskenFunctor`, we
     show over any nontrivial commutative ring $F$ (including $\mathbb{R}$ and $\mathbb{C}$) that
     there exists a nonzero $F$-Lie algebra homomorphism $\mathcal{L}(C_3) \to \mathcal{L}(C_5)$
     (mapping the 1-dimensional abelian Lie algebra $\mathcal{L}(C_3)$ into the 2-dimensional
     abelian Lie algebra $\mathcal{L}(C_5)$, spanned by $b - b^{-1}$ and $b^2 - b^{-2}$), whereas
     $\mathrm{Hom}_{\mathrm{Grp}}(C_3, C_5) = \{1\}$ forces every induced morphism
     $T(\bar{f}) = \hat{f}$ to vanish. Similarly, on a single object $\mathcal{L}(C_3)$ over
     $\mathbb{R}$ or $\mathbb{C}$, scalar multiplication by $2$ is a Lie algebra endomorphism not
     of the form $\hat{f}$ for any $f : C_3 \to C_3$
     (`Papers.arxiv_2107_11753.plesken_c3_mul_two_not_in_image`).
   - *Repair*: When $\mathcal{C}_{PLG}$ is restricted to the wide subcategory
     `PleskenInducedLieCat F` whose morphisms are the group-homomorphism-induced Plesken Lie
     homomorphisms $\{\hat{f} \mid f : G_i \to G_j\}$ (matching the subgroup category formula in
     Example 7, line 331, and the proof of Corollary 1), the factored functor
     `groupAlgebraToPleskenInducedFunctor F` (as well as `subgroupPleskenInducedFunctor F G`) is
     full (`full_groupAlgebraToPleskenInducedFunctor`, `full_subgroupPleskenInducedFunctor`).

2. **Examples 6 and 7 (`Category_of_Lie_algebras_24th_July.tex`, lines 287–294 and 314): Pairwise non-isomorphism of $H_1, H_2, H_3, H_4 \le H(\mathbb{R})$.**
   - *Source statement*: Examples 6 and 7 introduce $H_1 = \{I\}$,
     $H_2 = \left\{\left(\begin{smallmatrix} 1 & 0 & b \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{smallmatrix}\right) : b \in \mathbb{R}\right\}$,
     $H_3 = \left\{\left(\begin{smallmatrix} 1 & 0 & b \\ 0 & 1 & c \\ 0 & 0 & 1 \end{smallmatrix}\right) : b, c \in \mathbb{R}\right\}$,
     and $H_4 = H(\mathbb{R})$ as "non-isomorphic subgroups" without qualifying whether isomorphism
     is taken in the category of topological/Lie groups or abstract groups.
   - *Counterexample (abstract groups)*: As abstract groups, $H_2 \cong (\mathbb{R}, +)$ and
     $H_3 \cong (\mathbb{R}^2, +)$ are both $\mathbb{Q}$-vector spaces of dimension continuum
     $\mathfrak{c}$, hence isomorphic as abstract groups
     (`Papers.arxiv_2107_11753.nonempty_heisH2_mulEquiv_heisH3`).
   - *Repair*: Equipped with the subspace topology from $H(\mathbb{R})$, the four subgroups
     $H_1, H_2, H_3, H_4$ are pairwise non-isomorphic as topological groups
     (`Papers.arxiv_2107_11753.heis_topological_pairwise_nonIso`).

3. **Examples 6 and 7 (`Category_of_Lie_algebras_24th_July.tex`, lines 298–309 and 321–328): Matrix-space equations for $L_{\mathbb{F}H_i}$ and $\mathcal{L}(H_i)$.**
   - *Source statement*: After defining $L_{\mathbb{F}H_i}$ as the formal group algebra
     $\mathbb{F}H_i$ with commutator bracket (Definition 4 and Section 3) and $\mathcal{L}(H_i)$ as
     the span of $\hat{g} = g - g^{-1}$ in $\mathbb{F}H_i$ (Definition 5), Examples 6 and 7 write
     equalities identifying $L_{\mathbb{F}H_i}$ and $\mathcal{L}(H_i)$ directly with finite-dimensional
     spaces of $3 \times 3$ matrices obtained by evaluating formal sums $\sum_k \lambda_k A_k$ inside
     $M_3(\mathbb{F})$ (implicitly requiring $\mathbb{R} \subseteq \mathbb{F}$ so real entries scale
     by $\lambda_k \in \mathbb{F}$).
   - *Counterexamples*: For every subgroup $H \le H(\mathbb{R})$ containing $H_2$ (hence for
     $H_2, H_3, H_4$) and any field $F$ extending $\mathbb{R}$ (such as $\mathbb{R}$ or $\mathbb{C}$),
     both `MonoidAlgebra F H` and `MonoidAlgebra.pleskenLieAlgebra F H` are infinite-dimensional
     over $F$ (`not_finiteDimensional_monoidAlgebra`, `not_finiteDimensional_pleskenLieAlgebra`),
     and the canonical matrix evaluation Lie homomorphisms `subgroupMatrixLieEval F H` and
     `subgroupPleskenMatrixLieEval F H` have nontrivial kernels
     (`subgroupMatrixLieEval_not_injective`, `subgroupPleskenMatrixLieEval_not_injective`).
   - *Repair*: Formalizing the canonical matrix evaluation $\mathbb{F}$-Lie algebra homomorphisms
     `subgroupMatrixLieEval F H` and `subgroupPleskenMatrixLieEval F H` for any `[Field F] [Algebra ℝ F]`,
     their images in $M_3(F)$ match the exact matrix subspaces displayed in Examples 6 and 7 of
     dimensions $1, 2, 3, 4$ and $0, 1, 2, 3$ respectively (`range_subgroupMatrixLieEval_heisH1`–`4`,
     `range_subgroupPleskenMatrixLieEval_heisH1`–`4`, with the image of $\mathcal{L}(H_4)$ equal to
     `TauCeti.heisenberg F`).

## Source & Attribution

- **Title**: *On category of Lie algebras*
- **Author(s)**: P G Romeo, Arjun S N
- **Copyright**: Copyright © 2021 P G Romeo, Arjun S N (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11753v1 (`arXiv:2107.11753v1`); arXiv math.CT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, examples, theorems, and corollaries of `arXiv:2107.11753v1`
(`Category_of_Lie_algebras_24th_July.tex`) are formalized in Lean 4 on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers, verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

Where compiled statements in Section 4 exhibit mathematical discrepancies under the paper's
definitions (the fullness claim of Corollary 1 when $\mathcal{C}_{PLG}$ contains all Lie algebra
homomorphisms, and the literal matrix-equality and abstract group non-isomorphism phrasing in
Examples 6 and 7), we formalize both explicit counterexamples and the sharp amended statements;
see `## Formalization Notes` for details.

## Module Overview

- `PaperLib/Algebra/Lie/Plesken.lean`: Universe-polymorphic development of Plesken generators
  `MonoidAlgebra.pleskenGen`, the Plesken Lie subalgebra `MonoidAlgebra.pleskenLieAlgebra`,
  closed commutator identities, vanishing and abelianness criteria, and the functors
  `MonoidAlgebra.groupAlgebraLieFunctor` and `MonoidAlgebra.pleskenLieFunctor` from `GrpCat` to
  `TauCeti.LieAlgCat`.
- `Papers/arxiv_2107_11753/Preliminaries.lean`: Section 2 preliminaries — categories, single-object
  group categories (`CategoryTheory.SingleObj`), functors, Lie algebras, commutator Lie algebra on
  `Module.End F V`, group algebras `MonoidAlgebra F G`, and the cyclic group algebra
  $\mathbb{C}[C_3]$ (`CyclicThree`).
- `Papers/arxiv_2107_11753/PleskenExamples.lean`: Section 3 — Proposition 1
  (`prop_one_groupAlgebraLieHom`), Definition 5 and Lemma 1 (`lemma_one_plesken_subalgebra`),
  Example 4 showing $\dim_{\mathbb{C}} \mathcal{L}(S_3) = 1$ and abelianness
  (`finrank_pleskenLieAlgebra_s3`, `isLieAbelian_pleskenLieAlgebra_s3`), and Proposition 2
  (`prop_two_pleskenLieHom`).
- `Papers/arxiv_2107_11753/CategoriesAndFunctors.lean`: Section 4 categorical constructions —
  categories `GroupAlgebraLieObj F`, `SubgroupLieAlgObj F G` (Example 5), `PleskenLieObj F`, and
  the wide subcategory `PleskenInducedLieCat F`; Theorem 1 (`groupAlgebraToPleskenFunctor`,
  `groupAlgebraToPleskenInducedFunctor`, `subgroupPleskenFunctor`); Corollary 1 non-fullness
  counterexamples (`not_full_groupAlgebraToPleskenFunctor`, `plesken_c3_mul_two_not_in_image`) and
  wide-subcategory fullness (`full_groupAlgebraToPleskenInducedFunctor`); and Example 8
  non-faithfulness via the Klein four-group (`not_faithful_groupAlgebraToPleskenFunctor`).
- `Papers/arxiv_2107_11753/HeisenbergExamples.lean`: Section 4 Examples 6 and 7 on
  `TauCeti.HeisenbergGroup ℝ` — subgroup chain $H_1 < H_2 < H_3 < H_4$, pairwise topological-group
  non-isomorphism (`heis_topological_pairwise_nonIso`) alongside abstract $H_2 \cong H_3$
  (`nonempty_heisH2_mulEquiv_heisH3`), matrix evaluation Lie homomorphisms into $M_3(F)$ with
  ranges of dimensions $1, 2, 3, 4$ (Example 6) and $0, 1, 2, 3$ (Example 7, identifying the image
  of $\mathcal{L}(H_4)$ with `TauCeti.heisenberg F`), and non-injectivity / infinite-dimension
  theorems (`subgroupMatrixLieEval_not_injective`, `subgroupPleskenMatrixLieEval_not_injective`,
  `not_finiteDimensional_pleskenLieAlgebra`, `not_finiteDimensional_monoidAlgebra`).
