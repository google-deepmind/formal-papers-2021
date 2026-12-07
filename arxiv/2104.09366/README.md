# Simple Type Theory is not too Simple: Grothendieck's Schemes without Dependent Types

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, propositions, lemmas,
theorems, and corollaries of:

- **Authors**: Anthony Bordg, Lawrence Paulson, and Wenda Li
- **Title**: *Simple Type Theory is not too Simple: Grothendieck's Schemes without Dependent Types*
- **Source**: `arXiv:2104.09366` (`arXiv:2104.09366v3`, <https://arxiv.org/abs/2104.09366>),
  *Experimental Mathematics* (2022), DOI: <https://doi.org/10.1080/10586458.2022.2062073>

## Formalization Notes

- **Authors**: Anthony Bordg, Lawrence Paulson, and Wenda Li
- **Title**: *Simple Type Theory is not too Simple: Grothendieck's Schemes without Dependent Types*
- **Source**: `arXiv:2104.09366v3` (<https://arxiv.org/abs/2104.09366>), *Experimental Mathematics* (2022), DOI `10.1080/10586458.2022.2062073`

None.

## Source & Attribution

- **Title**: *Simple Type Theory is not too Simple: Grothendieck's Schemes without Dependent Types*
- **Author(s)**: Anthony Bordg, Lawrence Paulson, and Wenda Li
- **Copyright**: Copyright © 2022 Anthony Bordg, Lawrence Paulson, and Wenda Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.09366 (`arXiv:2104.09366`, `arXiv:2104.09366v3`); DOI: https://doi.org/10.1080/10586458.2022.2062073; *Experimental Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2104_09366` and are exported by
`Papers/arxiv_2104_09366.lean`. Every mathematical definition, locale specification, proposition,
lemma, theorem, and corollary compiled in Section 3 (*Schemes in Isabelle/HOL*, lines 169–1261)
of `article.tex` is proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero open-conjecture or preprint hypotheses. Sections 1, 2, and 4 of the paper
present historical context, Isabelle/HOL locale engineering notes, and comparative remarks on type
theories rather than additional mathematical theorems.

In addition to formalizing the paper's explicit carrier-set ("without dependent types") development
faithfully—including totalized junk elements on sheaves, non-commutative rings and local rings in
Section 3 (*Local Rings*, lines 986–1057), and ring-universe quantification in the `affine_scheme`
and `scheme` predicates—this formalization proves bidirectional bridges to Mathlib's canonical
algebraic-geometry hierarchy (`TopCat.Sheaf CommRingCat`, `TopCat.Presheaf.stalk`,
`AlgebraicGeometry.LocallyRingedSpace`, `AlgebraicGeometry.Spec`, `AlgebraicGeometry.Scheme`, and
`AlgebraicGeometry.IsAffine`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2104_09366.lean` | Umbrella re-exporting all modules of the formalization |
| `Papers/arxiv_2104_09366/Topology.lean` | §3 (*Elements of Topology*, lines 172–237): carrier-set topological spaces (`IsTopSpace`), generated topologies (`GeneratedTopology`), open covers (`IsCoverOfSubset`, `IsOpenCoverOfSubset`, `IsOpenCoverOfOpenSubset`), subspaces (`indIsOpen`), continuous maps (`IsContinuousMap`), homeomorphisms (`IsHomeomorphism`), and bridges to Mathlib `TopologicalSpace` / `Homeomorph` |
| `Papers/arxiv_2104_09366/CarrierAlgebra.lean` | §3 (*The Zariski Topology*, *Sheaves of Rings*, *Local Rings*): carrier-set monoids, abelian groups, non-commutative and commutative rings (`IsRing`, `IsCommRing`), homomorphisms (`IsRingHom`, `IsExtMap`, `IsRingIso`), ideals, prime/maximal ideals, and non-commutative local rings (`IsLocalCarrierRing`, `IsLocalCarrierRingHom`, plus `Quaternion ℝ` witness) |
| `Papers/arxiv_2104_09366/CarrierLocalization.lean` | §3 (*Localizations of Rings*, lines 639–743): multiplicative submonoids (`IsSubmonoid`), explicit fraction localizations `locCarrier` (`S⁻¹R`), localizations at prime ideals `localRingAtCarrier` (`R_𝔭`), and `RingEquiv` bridges to Mathlib `Localization` and `Localization.AtPrime` |
| `Papers/arxiv_2104_09366/PresheafAndSheaf.lean` | §3 (*Sheaves of Rings*, lines 397–637): presheaves (`IsPresheafOfRings`) and sheaves of rings (`IsSheafOfRings`) with designated junk element `b` on `∅`, cover-based glueing (`IsSheafOfRings.glueing_of_cover`, `IsSheafOfRings.existsUnique_glue`), open-subspace restrictions (`indSheaf`), pushforward sheaves (`imSheaf`), and morphisms/isomorphisms (`IsPresheafHom`, `IsSheafHom`, `IsSheafIso`) |
| `Papers/arxiv_2104_09366/MathlibSheafBridge.lean` | Canonical carrier-set representation (`MathlibSheafSection`, `mathlibSheafCarrier`) turning any Mathlib `TopCat.Sheaf CommRingCat.{u} X` into an explicit-carrier `IsSheafOfRings` with `RingEquiv` on sections |
| `Papers/arxiv_2104_09366/DirectLimit.lean` | §3 (*Direct Limit of a Presheaf of Rings*, lines 840–949): directed open families (`IsDirectedOpenFamily`), explicit direct limits of presheaves (`directLimCarrier`, `directLimRel`, `directLimClass`), induced ring operations, canonical maps (`canonicalFun`), universal map `directLimDesc`, and universal property (`directLim_universal_property`) |
| `Papers/arxiv_2104_09366/ZariskiTopology.lean` | §3 (*The Zariski Topology*, lines 244–395): prime spectrum `specCarrier`, Zariski closed sets `closedSubsets` (`V(𝔞)`), Zariski opens `isZariskiOpen`, principal opens `basicOpenCarrier` (`D(f)`), topological axioms (`zariski_isTopSpace`), neighborhood basis (`exists_basicOpenCarrier_subset_of_isZariskiOpen`), and `specHomeomorphPrimeSpectrum` to `PrimeSpectrum ↥R` |
| `Papers/arxiv_2104_09366/RingedSpaceAndStalk.lean` | §3 (*Ringed Spaces*, lines 807–838; *Stalks*, lines 951–984; *Locally Ringed Spaces*, lines 1128–1161): ringed spaces (`IsRingedSpace`), morphisms/isomorphisms (`IsRingedSpaceHom`, `IsRingedSpaceIso`), direct-limit stalks (`stalkCarrier`), restriction stalk isomorphism (`indSheafStalkToStalk_isRingIso`), and functorial stalk maps (`inducedStalkMorphism`) |
| `Papers/arxiv_2104_09366/StructureSheaf.lean` | §3 (*The Spectrum of a Ring*, lines 745–805): regular sections (`isRegularSection`), structure sheaf `sheafSpec` on `Spec R`, gluing and locality (`sheafSpec_isSheaf`), and `Spec ℤ` benchmark (`int_basicOpen_two_constFrac_benchmark`) |
| `Papers/arxiv_2104_09366/LocallyRingedSpace.lean` | §3 (*Locally Ringed Spaces*, lines 1059–1191): locally ringed spaces (`IsLocallyRingedSpace`), open-subspace stability (`indSheaf_isLocallyRingedSpace`), canonical stalk isomorphism `𝒪_{Spec R, 𝔭} ≅ R_𝔭` (`stalkToLocalRingAt_isRingIso`, Proposition 3.15), `spec_isLocallyRingedSpace` (Corollary 3.16), and morphisms/isomorphisms (`IsLocallyRingedSpaceHom`, `IsLocallyRingedSpaceIso`) |
| `Papers/arxiv_2104_09366/Scheme.lean` | §3 (*Schemes*, lines 1193–1261): affine schemes (`IsAffineSchemeWith`, `IsAffineSchemeIn`), quasi-compactness (`IsAffineSchemeWith.compactSpace_subtype`, `IsAffineSchemeIn.compactSpace_subtype`), Grothendieck schemes (`IsSchemeIn`), `IsAffineSchemeWith.isSchemeIn_univ` (`affine_scheme_is_scheme`), `empty_scheme_isSchemeIn_identityOn` (`empty_scheme_is_scheme`), zero-ring affine witness (`empty_scheme_isAffineSchemeWith_zeroRing`), and `Spec ℤ` (`spec_int_isSchemeIn_univ`) |
| `Papers/arxiv_2104_09366/MathlibLocallyRingedSpaceBridge.lean` | Stalk ring isomorphism (`explicitStalkToMathlibStalk_isRingIso`, `mathlibStalkRingEquiv`) to `TopCat.Presheaf.stalk`, functorial bridge for `AlgebraicGeometry.LocallyRingedSpace` objects/morphisms/isomorphisms, and open-subscheme isomorphism (`indSheaf_openSubscheme_isLocallyRingedSpaceIso`) to `Scheme.Opens.toScheme` |
| `Papers/arxiv_2104_09366/MathlibSpecSheafBridge.lean` | Base continuous map `mathlibSpecBase`, fiber `RingEquiv` (`localRingAtEquivStructureSheafLoc`), regular-section lift `mathlibSpecSectionOf`, `mathlibSpecSheafHom`, and forward `IsRingedSpaceHom` to `specCarrier R` |
| `Papers/arxiv_2104_09366/MathlibSpecBridge.lean` | Inverse morphism and explicit `IsLocallyRingedSpaceIso` (`mathlibSpec_isLocallyRingedSpaceIso_spec`, `spec_isLocallyRingedSpaceIso_mathlibSpec`) between `specCarrier R` and `AlgebraicGeometry.Spec` (`zero ≠ one`), plus empty zero-ring spectrum (`specCarrier_eq_empty_and_isEmpty_primeSpectrum_of_zero_eq_one`) |
| `Papers/arxiv_2104_09366/MathlibSchemeBridge.lean` | Proof that every `X : AlgebraicGeometry.Scheme.{u}` satisfies `IsSchemeIn` in the same universe (`mathlibScheme_isSchemeIn`), affine-scheme bridge (`mathlibAffineScheme_isAffineSchemeIn`), quasi-compactness obstruction (`compactSpace_of_mathlibScheme_isAffineSchemeIn`), and non-affine scheme witness `∐_{n : ℕ} Spec ℤ` (`nonAffineScheme_countableSpecInt_isSchemeIn_and_not_isAffineSchemeIn`) |

## Key Paper Results & Lean Declarations

| Source (`article.tex`) | Mathematical Statement | Lean Declaration |
|:--- |:--- |:--- |
| §3 (*Elements of Topology*, lines 172–237) | Carrier-set topological spaces, generated topologies, covers, subspaces, continuous maps, and homeomorphisms | `IsTopSpace`, `generatedTopology_isTopSpace`, `indIsOpen_isTopSpace`, `IsContinuousMap`, `IsHomeomorphism` |
| §3 (*The Zariski Topology*, lines 244–395) | Ideals, prime ideals, `Spec R`, Zariski closed/open sets, and `zariski_is_topological_space` | `IsIdeal`, `IsPrimeIdeal`, `specCarrier`, `closedSubsets`, `isZariskiOpen`, `zariski_isTopSpace` |
| §3 (*Sheaves of Rings*, lines 397–637) | Presheaves and sheaves of rings with junk element on `∅`, open restrictions (`ind_sheaf`), and pushforwards (`im_sheaf`) | `IsPresheafOfRings`, `IsSheafOfRings`, `indSheaf_isSheaf`, `imSheaf_isSheaf` |
| §3 (*Localizations of Rings*, lines 639–743) | Explicit localization `S⁻¹R` of a commutative ring at a submonoid and `R_𝔭` at a prime ideal | `loc_isCommRing`, `localRingAt_isCommRing`, `localRingAt_isLocalCarrierRing` |
| §3 (*The Spectrum of a Ring* & *Ringed Spaces*, lines 745–838) | Regular sections, structure sheaf `𝒪_{Spec R}` (`sheaf_spec_is_sheaf`), ringed spaces, and morphisms of ringed spaces | `isRegularSection`, `sheafSpec_isSheaf`, `sheafSpec_isCommRing`, `IsRingedSpace`, `IsRingedSpaceHom` |
| §3 (*Direct Limit of a Presheaf of Rings* & *Stalks*, lines 840–984) | Direct limits over directed open families, universal property, and direct-limit stalks | `directLim_isRing`, `canonicalFun_isRingHom`, `directLim_universal_property`, `stalk_isRing` |
| §3 (*Local Rings*, lines 986–1057) | Maximal ideals, non-commutative local rings (`local_ring`), local homomorphisms, and `local_ring_at_is_local` | `IsMaxIdeal`, `IsLocalCarrierRing`, `localRingAt_isLocalCarrierRing`, `IsLocalCarrierRingHom` |
| §3 (*Locally Ringed Spaces*, Proposition 3.15, Corollary 3.16, lines 1059–1191) | Canonical stalk isomorphism `𝒪_{Spec R, 𝔭} ≅ R_𝔭` (Proposition 3.15), `(Spec R, 𝒪_{Spec R})` is a locally ringed space (Corollary 3.16), induced stalk maps, and `iso_locally_ringed_spaces` | `stalkToLocalRingAt_isRingIso`, `spec_isLocallyRingedSpace`, `inducedStalkMorphism_isRingHom`, `isLocallyRingedSpaceIso_iff_exists_inv` |
| §3 (*Schemes*, lines 1193–1261) | `affine_scheme` and `scheme` locales, `spec_is_affine_scheme`, `affine_scheme_is_scheme`, and `empty_scheme_is_scheme` | `IsAffineSchemeIn`, `spec_isAffineSchemeWith`, `IsSchemeIn`, `IsAffineSchemeWith.isSchemeIn_univ`, `empty_scheme_isSchemeIn_identityOn` |
