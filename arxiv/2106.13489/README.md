# Semialgebras and Weak Distributive Laws

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Strict equality $K \circ F^{M^s} = F^M$ in Section 6 (`conclusion.tex:52-54`, `arXiv:2106.13489`)

- **Statement in source**: At `conclusion.tex:52-54` (`arXiv:2106.13489`),
  after introducing Garner's idempotent-splitting reflector $K: \mathrm{EM}(M^s) \to
  \mathrm{EM}(M)$ (satisfying $K \dashv I$ and $I \dashv K$), the text remarks that
  *"while this only implies $K \circ F^{M^s}$ and $F^M$ are isomorphic, since both are left
  adjoints to $U^M$, one can also prove they are equal."*
- **Issue**: Under the paper's standing assumptions (a category $\mathbf{C}$ with coproducts and
  split idempotents, and a monad $M$ on $\mathbf{C}$), the strict functor equality
  $K \circ F^{M^s} = F^M$ cannot hold in full generality without a further hypothesis ruling out
  collisions in the chosen coproduct objects $X \mapsto X \amalg MX$. Specifically, if distinct
  isomorphic objects $X_1 \neq X_2$ in $\mathbf{C}$ are assigned the same free $M^s$-algebra
  $F^{M^s} X_1 = F^{M^s} X_2$ while $F^M X_1 \neq F^M X_2$, then no functor
  $K : \mathrm{EM}(M^s) \to \mathrm{EM}(M)$ (whether adjoint to $I$ or not) can satisfy
  $K \circ F^{M^s} = F^M$.
- **Counterexample and formalization**: Both the arbitrary-small-coproducts formulation and the
  binary-coproducts formulation are refuted under standard Lean axioms in
  `Papers/arxiv_2106_13489/ConclusionAdjunctions.lean`:
  - `Papers.arxiv_2106_13489.not_exists_semifreeAlgebraReflector_free_eq` constructs a locally
    small category (`AlmostSkelObj : Type 1`) with all small coproducts (`HasCoproducts.{0}`)
    and split idempotents (`IsIdempotentComplete`), together with $M = \mathrm{id}$, on which no
    $K$ can satisfy $K \circ F^{M^s} = F^M$.
  - `Papers.arxiv_2106_13489.not_exists_semifreeAlgebraReflector_free_eq_small` gives the
    corresponding small-category counterexample (`AlmostSkelFinObj : Type 0`) with
    `HasBinaryCoproducts` and `IsIdempotentComplete`.
- **Resolution / adjusted formulation**:
  1. The unconditional natural isomorphism $K \circ F^{M^s} \cong F^M$ holds without extra
     hypotheses (`Papers.arxiv_2106_13489.semifreeFreeCompReflectorIso` and
     `Papers.arxiv_2106_13489.conclusion_adjunctions_and_commutation`).
  2. When $X \mapsto F^{M^s} X$ is injective on objects (`hinj: Function.Injective (fun X ↦
     (semifree M).free.obj X)` — satisfied, for example, whenever coproduct objects can be
     chosen injectively in $X$), overriding the idempotent splittings on free algebras with the
     canonical splitting `(M.obj X, coprod.inr, semifreeCollapse M X)` produces a reflector $K$
     with $K \dashv I$, $I \dashv K$, and strict equality $K \circ F^{M^s} = F^M$
     (`Papers.arxiv_2106_13489.exists_semifreeAlgebraReflector_free_eq_of_obj_inj`, whose joint
     non-vacuity is witnessed on a non-discrete two-object poset in
     `Papers.arxiv_2106_13489.nonempty_exists_semifreeAlgebraReflector_free_eq_witness`).
  3. At `conclusion.tex:51`, `$I \circ U^M = U^{M^s}$` is a minor composition-order typographical
     slip for `$U^{M^s} \circ I = U^M$`, proved unconditionally as
     `Papers.arxiv_2106_13489.algebraToSemifreeAlgebra_comp_forget`.

## Source & Attribution

- **Title**: *Semialgebras and Weak Distributive Laws*
- **Author(s)**: Daniela Petrişan, Ralph Sarkis
- **Copyright**: Copyright © 2021 Daniela Petrişan, Ralph Sarkis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13489 (`arXiv:2106.13489v3`); DOI: https://doi.org/10.4204/EPTCS.351.14; EPTCS 351, 2021, pp. 218-241
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, constructions, lemmas, propositions, theorems, remarks, and counterexamples of Daniela Petrişan and Ralph Sarkis, *Semialgebras and Weak Distributive Laws* (EPTCS 351, 2021, pp. 218-241; `arXiv:2106.13489`), in Lean 4 inside `namespace Papers.arxiv_2106_13489`.

All proofs use only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. Every theorem in Sections 2.1, 3, 4, 5.1-5.3, and 6 (including Appendix A.1-A.2) is proved unconditionally under standard Lean axioms, with the Section 6 strict-equality remark `K ∘ F^{M^s} = F^M` (`conclusion.tex:52-54`) formalized via its unconditional natural isomorphism `K ∘ F^{M^s} ≅ F^M`, a sharp repaired strict equality under object-injectivity of `F^{M^s}` (`exists_semifreeAlgebraReflector_free_eq_of_obj_inj`, plus a joint non-vacuity witness), and compiling counterexamples refuting strict equality in general (see `## Formalization Notes`). The open conjecture from Section 5.4 (Conjecture 5.4, `` in `exmps.tex:75-82`) is formalized as the explicit `Prop` definition `FirstOrder.Language.Variety.SemialgebraPresentationConjecture`, verified unconditionally on the empty variety and on all three Section 5 examples (maybe, semigroup, and finite distribution monads), and passed explicitly as a hypothesis in the conditional Section 6 corollaries in `Papers/arxiv_2106_13489/SemialgebraConjecture.lean`.

## Module Map

- **`Papers/arxiv_2106_13489.lean`**: Top-level entry point re-exporting all formalization modules below.
- **`Papers/arxiv_2106_13489/SemifreeMonad.lean`**: Construction of the semifree monad `M^s = id_C + M` (`semifree`), unit and associativity laws (`semifree_left_unit`, `semifree_right_unit`, `semifree_assoc`), strict isomorphism `EM(M^s) ≅ EM_s(M)` over `C` (`semialgebraIsoSemifreeAlgebra`), unit-composition idempotence (`semialgebra_unit_comp_idempotent`), and the monad-morphism inclusion `I : EM(M) ⥤ EM(M^s)` (`semifreeToMonad`, `algebraToSemifreeAlgebra`).
- **`Papers/arxiv_2106_13489/WeakDistributiveLaw.lean`**: Beck's bijection (`distributiveLawEquivStrictLifting`, `distributiveLawEquivMonadLifting`), unit-absorption correspondence between weak distributive laws `M ∘ T ⟹ T ∘ M` and liftings to `EM_s(M)` (`weakDistributiveLawEquivSemialgebraStrictLifting`, `weakDistributiveLawEquivSemialgebraMonadLifting`), conjugation between liftings to `EM_s(M)` and `EM(M^s)` (`semialgebraStrictLiftingEquivSemifreeStrictLifting`, `semialgebraMonadLiftingEquivSemifreeMonadLifting`), correspondence with restricted strong Beck distributive laws `M^s ∘ T ⟹ T ∘ M^s` (`weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw`), and the separation witness for the finite/arbitrary powerset monad over `· + Bool` (`plotkin_vs_semifree_setExcept_bool`).
- **`Papers/arxiv_2106_13489/MaybeSemialgebra.lean`**: Algebraic presentation of `maybeTypeMonad` via pointed sets and equational presentation of its semialgebras via `{a : 1, pt : 0}` (`maybeSemiVariety_presentsSemialgebra`), plus a concrete non-algebra witness on `Bool` (`not_mem_essImage_ofAlgebra_boolMaybeSemialgebra`).
- **`Papers/arxiv_2106_13489/SemigroupSemialgebra.lean`**: Algebraic presentation of `semigroupTypeMonad` via semigroups and equational presentation of its semialgebras via `{a : 1, · : 2}` (`semigroupSemiVariety_presentsSemialgebra`), plus a concrete non-algebra witness on `ℤ` (`not_mem_essImage_ofAlgebra_intSemigroupSemialgebra`).
- **`Papers/arxiv_2106_13489/DistributionSemialgebra.lean`**: Algebraic presentation of the finite distribution monad `distTypeMonad` via convex algebras and equational presentation of its semialgebras via `{a : 1, +_p : 2 | p ∈ (0, 1)}` (`distSemiVariety_presentsSemialgebra`), plus a concrete non-algebra witness on `ℝ × ℝ` (`not_mem_essImage_ofAlgebra_planeProjDistSemialgebra`).
- **`Papers/arxiv_2106_13489/SemialgebraConjecture.lean`**: Equivalence between presenting `M.Semialgebra` and presenting `EM(M^s)` (`presentsSemialgebra_iff_presentsMonad_semifree`), equivalence with `FirstOrder.Language.Variety.SemialgebraPresentationConjecture` (`semialgebraPresentationConjecture_iff_semifree`), unconditional confirmations for `maybeAlgVariety`, `semigroupAlgVariety`, and `distAlgVariety`, and conditional Section 6 corollaries assuming `SemialgebraPresentationConjecture`.
- **`Papers/arxiv_2106_13489/ConclusionAdjunctions.lean`**: Garner's idempotent-splitting reflector `K : EM(M^s) ⥤ EM(M)` (`semifreeAlgebraReflector`), simultaneous adjunctions `K ⊣ I` and `I ⊣ K` (`semifreeAlgebraReflectorAdj`, `algebraToSemifreeAlgebraAdj`), Garner adjunctions on `M.Semialgebra`, natural isomorphism `K ∘ F^{M^s} ≅ F^M` (`semifreeFreeCompReflectorIso`), sharp strict functor equality `K ∘ F^{M^s} = F^M` under object-injectivity (`exists_semifreeAlgebraReflector_free_eq_of_obj_inj`, witnessed non-vacuously by `nonempty_exists_semifreeAlgebraReflector_free_eq_witness`), counterexamples refuting un-repaired strict equality (`not_exists_semifreeAlgebraReflector_free_eq`, `not_exists_semifreeAlgebraReflector_free_eq_small`), and counterexamples refuting `K ∘ U^M` / `U^M ∘ K ≅ U^{M^s}` and `I ∘ F^M ≅ F^{M^s}` on `Monad.id (Type 0)`.
- **`## Formalization Notes`**: Discrepancy log and adjusted formulation notes for Section 6 (`conclusion.tex:51-54`).
- **Reusable domain foundations**: `PaperLib/CategoryTheory/Monad/Semialgebra.lean` (general monad semialgebras, weak distributive laws, and strict/monad liftings) and `PaperLib/ModelTheory/UniversalAlgebra/SemialgebraPresentation.lean` (concrete equational presentations of monads and semialgebras, syntactic `V.semialgebraVariety`, and `Variety.SemialgebraPresentationConjecture`).

## Source Correspondence

| Source statement | Location | Formalization declaration(s) |
|:--- |:--- |:--- |
| Monads, algebras, distributive & weak distributive laws, liftings | `background.tex:5-152` | `Mathlib.CategoryTheory.Monad`, `CategoryTheory.Monad.Semialgebra`, `CategoryTheory.Monad.WeakDistributiveLaw`, `CategoryTheory.Monad.SemialgebraStrictLifting`, `CategoryTheory.Monad.SemialgebraMonadLifting` |
| Proposition 2.7 (`prop:isodllifts`) | `background.tex:157-162` | `distributiveLawEquivStrictLifting`, `distributiveLawEquivMonadLifting` |
| Lemma 3.1 (`lem:unit-mus`) | `semifree.tex:33-72` | `semifree_right_unit`, `semifree_left_unit` |
| Lemma 3.2 (`lem:assoc-mus`) | `semifree.tex:73-123` | `semifree_paving_cell_a`, `semifree_assoc_inr`, `semifree_assoc` |
| Theorem 3.3 (`thm:semifreemonad`) | `semifree.tex:126-128` | `semifree` |
| Theorem 3.4 (`thm:isosemialgalg`) | `semifree.tex:130-185` | `semialgebraToSemifreeAlgebra`, `semifreeAlgebraToSemialgebra`, `semialgebraIsoSemifreeAlgebra`, `semialgebraEquivSemifreeAlgebra` |
| Remark 3.5 (`rem:idempot`) | `semifree.tex:187-194` | `semialgebra_unit_comp_idempotent` |
| Theorem 4.1 (`thm:wdlliftings`, `eqn:hypothesislifting`) | `dllifts.tex:48-61`, `appendix.tex:2-198` | `SemialgebraStrictLifting.SatisfiesUnitAbsorption`, `weakDistributiveLawEquivSemialgebraStrictLifting`, `weakDistributiveLawEquivSemialgebraMonadLifting` |
| Lemma 4.2 (`lem:liftingsemems`) | `dllifts.tex:69-90` | `semialgebraStrictLiftingEquivSemifreeStrictLifting`, `semialgebraMonadLiftingEquivSemifreeMonadLifting` |
| Theorem 4.3 (`thm:wdlanddl`, `eqn:restrictdlMs`) | `dllifts.tex:100-144` | `IsRestrictedSemifreeDistributiveLaw`, `weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw` |
| Powerset / exception separation witness | `intro.tex:99-109` | `setExceptSemifreeDistributiveLaw`, `plotkin_vs_semifree_setExcept_bool` |
| Theorem 5.1 (`thm:pressemimaybe`) | `exmps.tex:4-33` | `maybeSemiVariety`, `maybeSemiModelCatIsoSemialgebra`, `maybeSemiVariety_presentsSemialgebra` |
| Theorem 5.2 (`thm:pressemisemigroup`) | `exmps.tex:34-50`, `appendix.tex:201-273` | `semigroupSemiVariety`, `semigroupSemiModelCatIsoSemialgebra`, `semigroupSemiVariety_presentsSemialgebra` |
| Theorem 5.3 (`thm:pressemibary`) | `exmps.tex:51-73`, `appendix.tex:274-362` | `distSemiVariety`, `distSemiModelIsoSemialgebra`, `distSemiVariety_presentsSemialgebra` |
| Conjecture 5.4 (`conj:pressemialg`) | `exmps.tex:75-82` | `FirstOrder.Language.Variety.SemialgebraPresentationConjecture`, `semialgebraPresentationConjecture_iff_semifree`, example confirmations in `SemialgebraConjecture.lean` |
| Garner adjunctions & triangle commutation / counterexamples | `conclusion.tex:29-55` | `semifreeToMonad`, `algebraToSemifreeAlgebra_comp_forget`, `semifreeAlgebraReflectorAdj`, `algebraToSemifreeAlgebraAdj`, `semifreeFreeCompReflectorIso`, `exists_semifreeAlgebraReflector_free_eq_of_obj_inj`, `nonempty_exists_semifreeAlgebraReflector_free_eq_witness`, `not_exists_semifreeAlgebraReflector_free_eq`, `not_exists_semifreeAlgebraReflector_free_eq_small`, `not_nonempty_iso_forget_of_leftAdjoint`, `not_nonempty_iso_forget_of_rightAdjoint`, `free_comp_algebraToSemifreeAlgebra_not_iso` |
| Conjecture consequence for weak distributive laws | `conclusion.tex:63-68` | `presentsMonad_semifree_of_conjecture`, `restrictedSemifreeDistributiveLaw_lifts_to_semialgebraVariety` |
