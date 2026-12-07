# Categorical Semantics of Reversible Pattern-Matching (`arXiv:2109.05837`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kostia Chardonnet, Louis Lemonnier, and Benoît Valiron,
*"Categorical Semantics of Reversible Pattern-Matching"* (`arXiv:2109.05837`,
DOI `10.4204/EPTCS.351.2`, MFPS 2021).

Every compiled definition, lemma, property, theorem, corollary, and worked example of the source
paper is formalized inside `namespace Papers.arxiv_2109_05837`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with intended-domain
non-vacuity witnesses (`PInj` and `SubPId⊕_{a,b,c}`) and four formalization-note counterexamples
and repairs documented below.

## Source & Attribution

- **Title**: *Categorical Semantics of Reversible Pattern-Matching*
- **Author(s)**: Kostia Chardonnet, Louis Lemonnier, Benoît Valiron
- **Copyright**: Copyright © 2021 Kostia Chardonnet, Louis Lemonnier, Benoît Valiron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.05837 (`arXiv:2109.05837v3`); DOI: https://doi.org/10.4204/EPTCS.351.2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Modules

Modules under [`Papers/arxiv_2109_05837/`](Papers/arxiv_2109_05837/):

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2109_05837.Language` | Section 2 (`sec:language`) | Reversible language syntax, linear typing, pattern matching, operational semantics, determinism, subject reduction (`lem:sr`), termination (`lem:term`), and invertibility (`lem:inv`). |
| `Papers.arxiv_2109_05837.InverseCategory` | Section 3 (`sec:inv_cat`) | Restriction categories (`def:restr`), restriction functors (`def:restfun`), inverse categories (`def:invcat`, bridging to `TauCeti.DaggerCategory`), restriction and inverse compatibility (`def:restcomp`), natural partial order (`def:order`, `prop:order`), join inverse categories (`def:join`), and zero morphisms (`def:zero`, `lem:zeros`). |
| `Papers.arxiv_2109_05837.RigCategory` | Sections 4.1–4.2 | Disjointness tensors (`def:disten`), join inverse rig categories, morphism disjointness (`def:disj`), and orthogonality lemmas (`lem:comportho`, `lem:rightortho`, `lem:rescompa`). |
| `Papers.arxiv_2109_05837.PatternMatching` | Section 5.1 | Strong, linear, and weak non-decomposability (`def:snd`, `def:lnd`, `def:wnd`), pattern-matching and consistency (`def:match`, `def:consis`), correspondence and consistency theorems (`th:thecorresp`, `th:wconsis`, `th:sconsis`, `th:lc`), and finite-join selection. |
| `Papers.arxiv_2109_05837.Kastl` | Section 3.2 | The join inverse rig category `PInj` of sets and partial bijections, and Kastl's representation theorem (`th:kastl`). |
| `Papers.arxiv_2109_05837.Semantics` | Sections 4.3–4.4 | Denotational semantics of types, contexts, values, isos (`def:deniso`), and terms, value orthogonality (`lem:ortho`), and clause compatibility (`lem:compcompa`). |
| `Papers.arxiv_2109_05837.Adequacy` | Sections 5.2–5.3 | Non-decomposability of closed values (`lem:denct`), pattern-matching substitution (`lem:pmsound`), soundness (`cor:directsound`), closed-value injectivity, and adequacy (`th:adeq`). |
| `Papers.arxiv_2109_05837.PIdPlus` | Examples 3.8, 4.3 | Partial-identity inverse category `PId_S` (`ex:pid`) and join inverse rig category `PId⊕_S` (`ex:pidrig`), including `pidPlus_id1_not_wnd`. |
| `Papers.arxiv_2109_05837.SubPIdPlus` | Example 5.17 | Join inverse rig subcategory `SubPId⊕_{a,b,c}` (`ex:pidsub`) with `𝟙 1` linearly but not strongly non-decomposable. |
| `Papers.arxiv_2109_05837.PInjPow3` | Example 5.1 (`ex:nocopro`) | Coproduct-free full symmetric monoidal join-inverse subcategory `PInjPow3` of `PInj` on sets of cardinality `3 ^ n`, join-preserving tensor, pattern-matching properties, and `(⊗, α, β)` constants. |
| `Papers.arxiv_2109_05837.Examples` | Worked Examples & Notes | Worked examples (`ex:pattern`, `ex:compati`, `ex:nwc0`, `ex:nwc`, `ex:lndnsnd`), intended-domain witnesses (`PInj`, `SubPId⊕_{a,b,c}`), and standard-axiom counterexamples for `## Formalization Notes`. |

## Paper Claims to Lean Mapping

All declarations live in `namespace Papers.arxiv_2109_05837`.

| Paper Item (`main.tex` line) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Section 2.1: Syntax & Typing (`main.tex:377-508`) | `EnumSig`, `ValType`, `IsoType`, `Val`, `Iso`, `Term`, `Iso.inv`, `Val.freeVars`, `Ctx`, `CtxSplit`, `ValOrth`, `ValTyping`, `IsoTyping`, `TermTyping` | Faithful |
| Section 2.2 / Def. `def:reduction` (`main.tex:509-565`) | `Valuation`, `ValMatch`, `Val.subst`, `Step`, `Reduces` | Faithful |
| Remark: Determinism (`main.tex:573-576`) | `step_deterministic`, `reduces_normal_unique` | Faithful |
| Lemma `lem:sr`: Subject reduction (`main.tex:583-585`) | `subject_reduction`, `subject_reduction_multi` | Faithful |
| Lemma `lem:term`: Termination (`main.tex:587-590`) | `step_terminating`, `termination` | Faithful |
| Lemma `lem:inv`: Inverse (`main.tex:602-607`) | `iso_inv_typing`, `iso_inverse` | Faithful |
| Example `ex:pattern`: Pattern join (`main.tex:628-652`) | `swapLeftIso`, `swapRightIso`, `swapIso`, `example_pattern_compat`, `example_pattern_join` | Faithful |
| Def. `def:restr`: Restriction category (`main.tex:681-695`) | `RestrictionCategory`, `IsTotal` | Faithful |
| Example: Total restriction / `Pfn` (`main.tex:702-709`) | `trivialRestrictionCategory`, `Pfn`, `pfnRes` | Faithful |
| Def. `def:restfun`: Restriction functor (`main.tex:715-721`) | `IsRestrictionFunctor`, `functor_isRestrictionFunctor` | Faithful |
| Def. `def:invcat`: Inverse category (`main.tex:735-741`) | `InverseCategory`, `pinv_unique`, `InverseCategory.toDaggerCategory` | Faithful |
| Theorem `th:kastl`: Kastl's theorem (`main.tex:747-750`) | `PInj`, `PInjSet`, `ConcreteSubcategory`, `StrictCatIso`, `KastlSubcat`, `kastlIsoSubcategory` | Faithful |
| Example `ex:pid`: `PId_S` & `PId⊕_S` (`main.tex:752-782`, `843-851`) | `PId`, `PIdHom`, `pid_resLE_iff`, `PIdPlus`, `PIdPlusHom`, `pidPlus_resLE_iff` | Faithful |
| Def. `def:restcomp`: Compatibility (`main.tex:798-808`) | `ResCompat`, `SetResCompat`, `InvCompat`, `SetInvCompat` | Faithful |
| Example `ex:compati` (`main.tex:810-819`) | `exCompatiF`, `exCompatiG`, `exCompatiH`, `exCompati_fg_compat`, `exCompati_fh_not_compat` | Faithful |
| Def. `def:order` & Prop. `prop:order` (`main.tex:838-857`) | `ResLE`, `resLE_refl`, `resLE_trans`, `resLE_antisymm`, `resLE_comp_left`, `resLE_comp_right` | Faithful |
| Def. `def:join`: Joins (`main.tex:864-886`) | `JoinRestrictionCategory`, `JoinInverseCategory`, `pinv_sJoin`, `pinj_not_joinRestrictionCategory` | Repaired (Note 1) |
| Example 3.15: Joins in `PInj` (`main.tex:888-903`) | `exJoin_fg_eq_id`, `exJoin_h_le_l`, `exJoin_k_le_l`, `exJoin_hk_compat`, `exJoin_hk_le_l` | Faithful |
| Def. `def:zero` & Lemma `lem:zeros` (`main.tex:907-921`) | `zeroHom`, `zeroHom_comp`, `comp_zeroHom`, `pinv_zeroHom`, `res_zeroHom` | Faithful |
| Def. `def:disten`: Disjointness tensor (`main.tex:951-960`) | `DisjointnessTensor`, `sumObj`, `sumMap` | Faithful |
| Def.: Join inverse rig category (`main.tex:975-983`) | `JoinInverseRigCategory`, `tensorHom_zero_left`, `tensorHom_zero_right` | Faithful |
| Example `ex:pidrig`: `PId⊕_S` rig (`main.tex:985-1006`) | `JoinInverseRigCategory (PIdPlus S)`, `pidPlus_id1_not_wnd` | Faithful |
| Def. `def:disj`: Disjointness (`main.tex:1022-1024`) | `DisjointHom` | Faithful |
| Lemma `lem:comportho` (`main.tex:1032-1037`) | `disjointHom_comp_right` | Faithful |
| Lemma `lem:rightortho` (`main.tex:1050-1053`) | `disjointHom_comp_left` | Faithful |
| Lemma `lem:rescompa` (`main.tex:1062-1064`) | `resCompat_of_disjointHom` | Faithful |
| Section 4.3: Semantics of types & values (`main.tex:1080-1153`) | `EnumInterpretation`, `denoteType`, `denoteCtx`, `denoteVal`, `denoteVal_total`, `denoteVal_perm`, `denoteVal_ortho` (`lem:ortho`) | Repaired (Note 3) |
| Lemma `lem:compcompa` (`main.tex:1235-1239`) | `denoteClause`, `denoteClause_invCompat` | Faithful |
| Def. `def:deniso`: Iso & term semantics (`main.tex:1249-1266`) | `isoClauseSet`, `isoClauseSet_invCompat`, `denoteIso`, `denoteIso_inv`, `denoteTerm` | Faithful |
| Example `ex:nocopro` (`main.tex:1342-1362`) | `PInjPow3`, `PInjPow3Hom`, `MonoidalCategory PInjPow3`, `SymmetricCategory PInjPow3`, `pinjPow3_tensorHom_sJoin_right`, `pinjPow3_tensorHom_sJoin_left`, `pinjPow3_isLinearlyPatternMatching`, `pinjPow3_isStronglyPatternMatching`, `pinjPow3AlphaConst`, `pinjPow3BetaConst`, `pinjPow3_betaConst_total`, `pinjPow3_betaConst_disjoint`, `pinjPow3_id1_snd`, `pinjPow3_no_binary_coproduct` | Faithful |
| Def. `def:snd`: Strongly non-decomposable (`main.tex:1375-1379`, `1398-1400`) | `IsStronglyNonDecomposable`, `isStronglyNonDecomposable_iff_le_eq_zero_or_eq` | Repaired (Note 2) |
| Def. `def:lnd`, `def:wnd` & Remark (`main.tex:1381-1396`) | `IsLinearlyNonDecomposable`, `IsWeaklyNonDecomposable`, `snd_implies_lnd`, `lnd_implies_wnd` | Faithful |
| Example `ex:nwc0` (`main.tex:1404-1419`) | `NwcCat`, `NwcHom`, `nwc_id_wnd`, `nwc_f_not_wnd` | Faithful |
| Def. `def:match`: Pattern-matching (`main.tex:1447-1456`) | `IsWeaklyPatternMatching`, `IsLinearlyPatternMatching`, `IsStronglyPatternMatching` | Repaired (Note 1) |
| Def. `def:consis`: Consistency (`main.tex:1463-1470`) | `IsWeaklyConsistent`, `IsLinearlyConsistent`, `IsStronglyConsistent` | Faithful |
| Theorem `th:thecorresp` (`main.tex:1472-1475`) | `weaklyPatternMatching_of_consistent`, `linearlyPatternMatching_of_consistent`, `stronglyPatternMatching_of_consistent` | Faithful |
| Theorem `th:wconsis` (`main.tex:1482-1484`) | `weaklyConsistent_of_patternMatching`, `weaklyPatternMatching_iff_consistent` | Faithful |
| Example `ex:nwc` (`main.tex:1503-1509`) | `nwc_not_weaklyConsistent`, `nwc_not_weaklyPatternMatching` | Faithful |
| Theorem `th:sconsis` (`main.tex:1543-1545`) | `joinInverseCategory_stronglyConsistent`, `joinInverseCategory_stronglyPatternMatching` | Faithful |
| Example `ex:lndnsnd` (`main.tex:1562-1571`) | `LndNotSndCat`, `LndNotSndHom`, `lndNotSnd_id_lnd`, `lndNotSnd_id_not_snd` | Faithful |
| Theorem `th:lc` (`main.tex:1575-1577`) | `joinInverseCategory_linearlyConsistent`, `joinInverseCategory_linearlyPatternMatching` | Faithful |
| Theorem `lem:denct` (`main.tex:1621-1626`, `1656-1661`) | `denoteClosedVal_wnd`, `denoteClosedVal_lnd`, `denoteClosedVal_snd`, `denoteClosedVal_patternMatching_finJoin` | Faithful |
| Example `ex:pidsub`: `SubPId⊕_{a,b,c}` (`main.tex:1663-1677`) | `SubPIdPlus`, `SubPIdPlusHom`, `subPIdPlus_id1_ne_zero`, `subPIdPlus_id1_lnd`, `subPIdPlus_id1_not_snd` | Faithful |
| Lemma `lem:pmsound` (`main.tex:1695-1701`) | `denoteValuation`, `denoteVal_subst`, `pattern_matching_substitution`, `denoteIso_apply_closedVal_eq_clause` | Faithful |
| Corollary `cor:directsound`: Soundness (`main.tex:1787-1789`) | `denoteTerm_app`, `soundness`, `soundness_multi` | Faithful |
| Def. `def:opeq` & Theorem `th:adeq`: Adequacy (`main.tex:1798-1807`) | `OpEquiv`, `values_adequacy`, `adequacy`, `adequacy_of_reduces_to_val` | Repaired (Note 4) |
| Intended-domain non-vacuity witnesses | `pinj_swap_adequacy_witness`, `subPIdPlus_swap_adequacy_witness` | Verified |

## Formalization Notes

During formalization of `arXiv:2109.05837`, four minor statement-level refinements were needed so
that all definitions and downstream theorems hold as stated. Each note is accompanied by a
compiling counterexample under standard Lean axioms and a sharp repair with all downstream results
proved.

1. **Inverse compatibility for joins in inverse categories (`def:join`, `main.tex:864-886`;
   `def:match`, `main.tex:1447-1456`, `arXiv:2109.05837`)**:
   Definition `def:join` defines a join inverse category as an inverse category equipped with joins
   for all *restriction-compatible* (`f ⌣ g`) sets of morphisms, and Definition `def:match` remarks
   that compatibility of inverses is not needed for pattern-matching. In any inverse category,
   however, two morphisms admitting a common upper bound under `ResLE` are automatically *inversely
   compatible* (`f ⌣ g` and `f° ⌣ g°`), proved in
   `Papers.arxiv_2109_05837.invCompat_of_has_upper_bound`. In particular, in `PInj`, two
   partial bijections `Fin 2 ⟶ PUnit` with disjoint domains both mapping to the unique element of
   `PUnit` are restriction-compatible yet admit no upper bound
   (`Papers.arxiv_2109_05837.pinj_resCompat_no_upper_bound`), so `PInj` itself admits no
   `JoinRestrictionCategory` instance (`Papers.arxiv_2109_05837.pinj_not_joinRestrictionCategory`),
   and any inverse category with a disjointness tensor admitting joins of all
   restriction-compatible pairs collapses so that `𝟙 (A ⊕ A) = 0`
   (`Papers.arxiv_2109_05837.disjointness_resCompat_joins_collapse`). Following standard join inverse
   category theory (Kaarsgaard, Axelsen, and Glück, 2017), `JoinInverseCategory` and
   `Is{Weakly,Linearly,Strongly}PatternMatching` are formalized over inverse-compatible (`InvCompat`
   / `SetInvCompat`) families, matching the rest of the paper (including `lem:compcompa` and
   `def:deniso`).

2. **Distinctness condition in strong non-decomposability (`def:snd`, `main.tex:1375-1379`,
   `arXiv:2109.05837`)**:
   Definition `def:snd` defines `h` to be strongly non-decomposable when `h = f ∨ g` implies
   `f = 0 ∨ g = 0`, without requiring `f ≠ g`. Taking `f = g = h` gives `h = h ∨ h`, which forces
   `h = 0` (`Papers.arxiv_2109_05837.isStronglyNonDecomposableLiteral_iff_eq_zero`), so even
   `𝟙 1` in `PInj` fails the literal statement (`Papers.arxiv_2109_05837.pinj_id1_not_snd_literal`).
   Adding `f ≠ g` (`Papers.arxiv_2109_05837.IsStronglyNonDecomposable`) yields the exact property
   described immediately afterward in `main.tex:1398-1400` (`∀ f ≤ h, f = 0 ∨ f = h`), proved
   equivalent in `Papers.arxiv_2109_05837.isStronglyNonDecomposable_iff_le_eq_zero_or_eq`.

3. **Codomain disjointness for enumeration constants (`main.tex:1089-1095`, `arXiv:2109.05837`)**:
   Section 4.3 requires the interpretations `f_α^i : 1 → ⟦α⟧` of constants of an enumeration type
   to be total and pairwise disjoint in the sense of Definition `def:disj` (`res f ∘ res g = 0`).
   Because total morphisms satisfy `res f = 𝟙 1`, domain-disjointness of two total morphisms out of
   `1` forces `𝟙 1 = 0` (`Papers.arxiv_2109_05837.total_disjointHom_forces_id_eq_zero`,
   instantiated in `PInj` by `Papers.arxiv_2109_05837.pinj_total_disjointHom_false`). What is
   needed for value orthogonality (`lem:ortho`) is codomain/range disjointness
   `DisjointHom (pinv f) (pinv g)` (equivalently `res (f°) ∘ res (g°) = 0`), which is the condition
   used in `Papers.arxiv_2109_05837.EnumInterpretation`.

4. **Operational equivalence on partial/stuck terms and non-degeneracy in adequacy (`def:opeq`,
   `th:adeq`, `main.tex:1798-1807`, `arXiv:2109.05837`)**:
   Two subtle points arise in Theorem `th:adeq`:
   - *Partial (non-exhaustive) isos*: Because clauses of an iso are not required to be exhaustive,
     a closed well-typed application `ω v` can be stuck (reducing to no value), with denotation `0`.
     Under the literal phrasing `∃ v, t₁ →* v ∧ t₂ →* v` (`OpEquivLiteral`), two closed stuck terms
     have equal denotation `0` while failing `OpEquivLiteral` (which is not reflexive on stuck
     terms), witnessed in `PInj` by `Papers.arxiv_2109_05837.adequacy_literal_stuck_counterexample`.
   - *Non-degeneracy (`𝟙 1 ≠ 0`)*: In the one-morphism join inverse rig category `TrivRigCat`
     (`𝟙 1 = 0`), `𝟙 1` is still linearly non-decomposable, yet distinct closed values (`inl ()`
     and `inr ()`) receive the same denotation without being operationally equivalent
     (`Papers.arxiv_2109_05837.adequacy_trivial_cat_counterexample`).

   Using Kleene equivalence `∀ v, t₁ →* v ↔ t₂ →* v` (`Papers.arxiv_2109_05837.OpEquiv`) and the
   non-degeneracy assumption `𝟙 (𝟙_ C) ≠ zeroHom (𝟙_ C) (𝟙_ C)`, full adequacy holds unconditionally
   for all closed well-typed terms (`Papers.arxiv_2109_05837.adequacy`), and the literal
   `OpEquivLiteral` equivalence holds whenever at least one term reduces to a value
   (`Papers.arxiv_2109_05837.adequacy_of_reduces_to_val`). Both are instantiated on concrete
   non-degenerate models in `PInj` (`Papers.arxiv_2109_05837.pinj_swap_adequacy_witness`) and
   `SubPId⊕_{a,b,c}` (`Papers.arxiv_2109_05837.subPIdPlus_swap_adequacy_witness`).

## Upstream Library Reuse

- **`Mathlib`**: `PEquiv`, `CategoryTheory.{Category,Functor,Iso,MonoidalCategory,BraidedCategory,SymmetricCategory}`,
  `Relation.ReflTransGen`, `List.Perm`, `Equiv`, and `Fin`.
- **`TauCeti`**: `TauCeti.DaggerCategory` (every `InverseCategory` canonically induces a
  `TauCeti.DaggerCategory` via `Papers.arxiv_2109_05837.InverseCategory.toDaggerCategory`).
- **`Cslib`**: `Cslib.Foundations.Relation.Termination` (`Relation.Terminating`, used in
  `Papers.arxiv_2109_05837.step_terminating` and `Papers.arxiv_2109_05837.termination`).
