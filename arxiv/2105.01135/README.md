# Partial Order in the Normal Category Arising from Normal Bands (`arXiv:2105.01135v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of C. S. Preenu,
A. R. Rajan, and K. S. Zeenath, *Partial Order in the Normal Category Arising from Normal Bands*
(`arXiv:2105.01135v1`).

## Source & Attribution

- **Title**: *Partial Order in the Normal Category Arising from Normal Bands*
- **Authors**: C S Preenu, A R Rajan, K S Zeenath
- **Publication / Preprint**: *Advances in Mathematics: Scientific Journal*, Volume 9 (2020);
  arXiv preprint `arXiv:2105.01135v1` (submitted 2021-05-03; https://arxiv.org/abs/2105.01135)
- **Copyright**: Copyright © 2021 C S Preenu, A R Rajan, and K S Zeenath (retained by the authors
  under the source license below).
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties
  (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2105_01135.lean`,
  `Papers/arxiv_2105_01135/*.lean`), `Papers/arxiv_2105_01135/README.md`, and
  `## Formalization Notes` are an AI-generated formalization adapted from the source
  preprint by translating and proving all definitions, propositions, and theorems in Lean 4.
- **Non-Endorsement Notice**: No endorsement of this adaptation by the original authors or
  licensors is implied.

## Scope & Carriers

- **Coverage**: Complete formalization of all compiled definitions, propositions, and theorems in
  Sections 1–2 of `main.tex` (including full proofs of the
  preliminary theorems cited in Section 1: uniqueness of normal factorizations in categories with
  normal factorization, the Yamada–Kimura structure theorem for normal bands, and the
  Preenu–Rajan–Zeenath characterization of normal categories arising from normal bands). All
  declarations in `Papers/arxiv_2105_01135/` are scoped inside `namespace Papers.arxiv_2105_01135`,
  and typeclass instances on upstream hom-types (`PartialOrder (I ⟶ J)` and `OrderTop (I ⟶ J)`)
  are scoped via `scoped[Papers.arxiv_2105_01135]`.
- **Carriers**: Built directly on Mathlib's `Semigroup` and `CategoryTheory` types together with
  `PaperLib.GroupTheory.Semigroup.{GreenRelations,ReesQuotient,Regular,StrongSemilattice,NormalCategory,LeftIdealCategory,NormalBand,StrongCone}`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2105_01135.lean` | Umbrella re-export module for `Papers.arxiv_2105_01135`. |
| `Papers/arxiv_2105_01135/Defs.lean` | Section 1–2 core definitions and canonical carrier aliases: `IsRightTranslation`, `IsLeftTranslation`, `innerRightTranslation`, `NormalFacCategory`, `LeftIdealCat`, `Cone`, `NormalCategory`, `principalCone`, `IsNormalBand`, `IsStrongCone`, `HasUniqueIso`, `HasUniqueRetraction`, `HasStrongConeAtEveryObj`, and `homLE`. |
| `Papers/arxiv_2105_01135/Preliminaries.lean` | Section 1: right/left translations, composition in $\mathcal{L}(S)$, `NormalFacCategory.inclFunctor`, Proposition 1.1 (uniqueness of normal factorizations, `im`, `epiPart`), bridge to `NormalCategory`, non-principal normal cones, Yamada–Kimura structure theorem (`yamada_kimura_normalBand_tfae`), strong cone characterization of $\mathcal{L}(B)$, and the `TwoLevelNormalBand` joint witness. |
| `Papers/arxiv_2105_01135/HomPartialOrder.lean` | Sections 2.1–2.3 & 2.8: scoped partial order on morphism sets $[B a, B b]$, order-ideal isomorphism $[B a, B b] \simeq_o \omega(a b)$, existence and formula $\rho(a, a b, b)$ for maximum morphisms, uniqueness of isomorphisms, and composition compatibility. |
| `Papers/arxiv_2105_01135/MaxMorphismsAndImages.lean` | Sections 2.4–2.7, Theorem 2.9 & Theorem 2.10: preservation of maximum morphisms under isomorphisms, inclusions, retractions, and epimorphic components, principal cone theorem, image characterization $f \le g \iff \mathrm{im}\, f \subseteq \mathrm{im}\, g$, and `TwoLevelNormalBand` witness. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1.1 (line 49): right/left translations, $\rho_u$, $\rho(e, u, f)$, and $\mathcal{L}(S)$ | `Defs.lean` / `Preliminaries.lean` | `Papers.arxiv_2105_01135.IsRightTranslation`, `Papers.arxiv_2105_01135.IsLeftTranslation`, `Papers.arxiv_2105_01135.innerRightTranslation`, `Papers.arxiv_2105_01135.innerLeftTranslation`, `Papers.arxiv_2105_01135.isRightTranslation_innerRightTranslation`, `Papers.arxiv_2105_01135.isLeftTranslation_innerLeftTranslation`, `Papers.arxiv_2105_01135.innerRightTranslation_comp`, `Papers.arxiv_2105_01135.innerRightTranslation_mem_leftPrincipalIdeal`, `Papers.arxiv_2105_01135.exists_idempotent_leftPrincipalIdeal_eq`, `Papers.arxiv_2105_01135.LeftIdealCat`, `Papers.arxiv_2105_01135.rMor_toFun_eq_innerRightTranslation`, `Papers.arxiv_2105_01135.rMor_comp_rMor`, `Papers.arxiv_2105_01135.rMor_comp_eqToHom_rMor`, `Papers.arxiv_2105_01135.incl_mkObj_eq_rMor`, `Papers.arxiv_2105_01135.normalCategory_leftIdealCat` |
| Definition 1.1 (lines 52–62): category with normal factorization | `Defs.lean` / `Preliminaries.lean` | `Papers.arxiv_2105_01135.NormalFacCategory`, `Papers.arxiv_2105_01135.NormalCategory.toNormalFacCategory`, `Papers.arxiv_2105_01135.NormalFacCategory.inclFunctor` |
| Proposition 1.1 (lines 64–69): uniqueness of $j$ and $f^\circ = q u$, and $\mathrm{im}\, f$ | `Preliminaries.lean` | `Papers.arxiv_2105_01135.NormalFacCategory.exists_canonical_fac`, `Papers.arxiv_2105_01135.NormalFacCategory.eq_of_epi_comp_incl`, `Papers.arxiv_2105_01135.NormalFacCategory.eq_of_normal_fac_eq`, `Papers.arxiv_2105_01135.NormalFacCategory.im`, `Papers.arxiv_2105_01135.NormalFacCategory.im_subLE`, `Papers.arxiv_2105_01135.NormalFacCategory.epiPart`, `Papers.arxiv_2105_01135.NormalFacCategory.epi_epiPart`, `Papers.arxiv_2105_01135.NormalFacCategory.epiPart_comp_incl`, `Papers.arxiv_2105_01135.NormalFacCategory.im_eq_of_normal_fac`, `Papers.arxiv_2105_01135.NormalFacCategory.epiPart_eq_of_normal_fac`, `Papers.arxiv_2105_01135.NormalFacCategory.im_eq_im`, `Papers.arxiv_2105_01135.NormalFacCategory.epiPart_eq_epiPart` |
| Definition 1.2 (lines 73–80): normal cone | `Defs.lean` | `Papers.arxiv_2105_01135.Cone` |
| Definition 1.3 & line 86 (lines 82–86): normal category, $\rho^u$, non-principal cones | `Defs.lean` / `Preliminaries.lean` | `Papers.arxiv_2105_01135.NormalCategory`, `Papers.arxiv_2105_01135.principalCone`, `Papers.arxiv_2105_01135.NormalFacCategory.toNormalCategory`, `Papers.arxiv_2105_01135.nonempty_normalCategory_iff_normalFac_and_cones`, `Papers.arxiv_2105_01135.exists_cone_not_principalCone` |
| Section 1.2 & Theorem 1.2 (``, lines 88–107): normal bands and Yamada–Kimura structure theorem | `Defs.lean` / `Preliminaries.lean` | `Papers.arxiv_2105_01135.IsNormalBand`, `Papers.arxiv_2105_01135.yamada_kimura_normalBand_tfae`, `Papers.arxiv_2105_01135.isNormalBand_of_strongSemilattice_decomp`, `Papers.arxiv_2105_01135.isNormalBand_tfae` |
| Section 1.3 & Definition 1.4 (lines 109–117): strong cones and principal cone property | `Defs.lean` / `Preliminaries.lean` | `Papers.arxiv_2105_01135.IsStrongCone`, `Papers.arxiv_2105_01135.principalCone_app_iso`, `Papers.arxiv_2105_01135.isStrongCone_principalCone`, `Papers.arxiv_2105_01135.unique_normal_fac_leftIdealCat` |
| Theorem 1.3 (``, lines 119–126): characterization of $\mathcal{L}(B)$ via (SC1)–(SC3) | `Defs.lean` / `Preliminaries.lean` | `Papers.arxiv_2105_01135.HasUniqueIso`, `Papers.arxiv_2105_01135.HasUniqueRetraction`, `Papers.arxiv_2105_01135.HasStrongConeAtEveryObj`, `Papers.arxiv_2105_01135.exists_normalBand_normalCatIso_leftIdealCat_iff` |
| Section 2 & Theorem 2.1 (lines 128–134): partial order on $[B a, B b]$ and order-ideal property | `Defs.lean` / `HomPartialOrder.lean` | `Papers.arxiv_2105_01135.homLE`, `Papers.arxiv_2105_01135.homLE_rMor_iff`, `Papers.arxiv_2105_01135.instPartialOrderHom`, `Papers.arxiv_2105_01135.rMor_le_rMor_iff`, `Papers.arxiv_2105_01135.rMor_le_rMor_iff_mul`, `Papers.arxiv_2105_01135.homOrderIsoIic`, `Papers.arxiv_2105_01135.homOrderIsoIicObj`, `Papers.arxiv_2105_01135.isLowerSet_Iic_mul` |
| Proposition 2.2 (lines 137–144): existence of maximum element in $[B a, B b]$ | `HomPartialOrder.lean` | `Papers.arxiv_2105_01135.maxHom`, `Papers.arxiv_2105_01135.le_maxHom`, `Papers.arxiv_2105_01135.instOrderTopHom`, `Papers.arxiv_2105_01135.exists_isGreatest_hom` |
| Proposition 2.3 (``, lines 147–157): compatibility with composition | `HomPartialOrder.lean` | `Papers.arxiv_2105_01135.comp_le_comp_right`, `Papers.arxiv_2105_01135.comp_le_comp_left`, `Papers.arxiv_2105_01135.comp_le_comp`, `Papers.arxiv_2105_01135.rMor_comp_le_rMor_comp_right`, `Papers.arxiv_2105_01135.rMor_comp_le_rMor_comp_left` |
| Proposition 2.4 (``, lines 161–169): $m \alpha$ is maximum for isomorphism $\alpha$ | `MaxMorphismsAndImages.lean` | `Papers.arxiv_2105_01135.isGreatest_comp_of_isIso`, `Papers.arxiv_2105_01135.top_comp_of_isIso` |
| Proposition 2.5 (lines 170–178): $j m$ is maximum for inclusion $j$ | `MaxMorphismsAndImages.lean` | `Papers.arxiv_2105_01135.incl_comp_top`, `Papers.arxiv_2105_01135.isGreatest_incl_comp` |
| Proposition 2.6 (``, lines 180–189): $m q$ is maximum for retraction $q$ | `MaxMorphismsAndImages.lean` | `Papers.arxiv_2105_01135.isGreatest_comp_of_isRetraction`, `Papers.arxiv_2105_01135.top_comp_of_isRetraction` |
| Proposition 2.7 (lines 192–198): $m f^\circ$ is maximum for any morphism $f$ | `MaxMorphismsAndImages.lean` | `Papers.arxiv_2105_01135.isGreatest_comp_epiPart`, `Papers.arxiv_2105_01135.top_comp_epiPart` |
| Proposition 2.8 (``, lines 201–208) and remark (line 208): maximum element $\rho(a, a b, b)$ and unique isomorphism | `HomPartialOrder.lean` | `Papers.arxiv_2105_01135.maxHom_mkObj_eq_rMor`, `Papers.arxiv_2105_01135.top_mkObj_eq_rMor`, `Papers.arxiv_2105_01135.isGreatest_rMor_mul`, `Papers.arxiv_2105_01135.isIso_rMor_mul_unique`, `Papers.arxiv_2105_01135.existsUnique_isIso_hom` |
| Theorem 2.9 (lines 209–217): principal cone $\rho^a(B b)$ is the maximum in $[B b, B a]$ | `MaxMorphismsAndImages.lean` | `Papers.arxiv_2105_01135.principalCone_app_eq_top`, `Papers.arxiv_2105_01135.isGreatest_principalCone_app`, `Papers.arxiv_2105_01135.principalCone_app_mkObj_eq_rMor` |
| Theorem 2.10 (lines 219–244): $\rho(a, u, b) \le \rho(a, v, b) \iff \mathrm{im}\, \rho(a, u, b) \subseteq \mathrm{im}\, \rho(a, v, b)$ | `MaxMorphismsAndImages.lean` | `Papers.arxiv_2105_01135.rMor_normal_fac_eq`, `Papers.arxiv_2105_01135.hom_le_iff_im_subLE`, `Papers.arxiv_2105_01135.rMor_le_rMor_iff_im_subset` |
| Joint non-degenerate witnesses on `TwoLevelNormalBand` | `Preliminaries.lean` / `MaxMorphismsAndImages.lean` | `Papers.arxiv_2105_01135.twoLevelNormalBand_preliminaries_witness`, `Papers.arxiv_2105_01135.twoLevelNormalBand_homPartialOrder_witness` |
