# Expected Utility Theory on Mixture Spaces Without the Completeness Axiom

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David McCarthy, Kalle Mikkola, and Teruji Thomas,
*Expected utility theory on mixture spaces without the completeness axiom* (`arXiv:2102.06898v1`),
inside `namespace Papers.arxiv_2102_06898` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Expected utility theory on mixture spaces without the completeness axiom*
- **Author(s)**: David McCarthy, Kalle Mikkola, Teruji Thomas
- **Copyright**: Copyright © 2021 David McCarthy, Kalle Mikkola, Teruji Thomas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06898 (`arXiv:2102.06898v1`); arXiv econ.TH (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, constructions, lemmas, propositions, theorems,
  examples, remarks, and mathematical footnotes in `arXiv:2102.06898v1` (Sections 1–5 and
  Appendices A–C).
- **Order convention**: `y ≤ x` in `Preorder M` represents weak preference `x ≿ y` (and `y < x`
  represents strict preference `x ≻ y`), so monotone mixture homomorphisms satisfy
  `y ≤ x → u y ≤ u x`.

## Module Map

| Module | Contents & Source Items |
|:--- |:--- |
| [`MixtureSpace.lean`](Papers/arxiv_2102_06898/MixtureSpace.lean) | `MixtureSpace`, `MixtureSpace.ofModule`, `IsModuleMixtureSpace`, `MixtureHom`, `MixtureEquiv`, `Convexity.StdSimplex ℝ X`, `isEmpty_mixtureEquiv_Ioo_stdSimplexBool` (Section 2.1, finite-dimensional mixture spaces note) |
| [`MixturePreorder.lean`](Papers/arxiv_2102_06898/MixturePreorder.lean) | `MixtureSubspace`, `MixtureIndependent`, `mixDim`, `IsMixturePreorder` (`SI`), `IsIndep` (`Ind`), `IsMixtureContinuous` (`MC`), `IsHersteinMilnor` (`HM`), `IsWeaklyContinuous` (`WCon`), `IsAumannContinuous` (`Au`), `HasMultiRep` (`MR`), `HasStrictMultiRep` (`SMR`), `WeaklyDominates`, `HasCountableDomination` (`CD`), `HasSingletonDomination` (`SD`), `IsArchimedeanDom` (`Ar`), `IsVNMArchimedean`, `QuotientMixture` (Section 2, quotient mixture space note) |
| [`Barycenter.lean`](Papers/arxiv_2102_06898/Barycenter.lean) | Finite barycenters `StdSimplex.barycenter`, `barycenter_mem_mixtureSpan`, `exists_stdSimplex_of_mem_mixtureSpan` |
| [`EfficientEmbedding.lean`](Papers/arxiv_2102_06898/EfficientEmbedding.lean) | `EfficientEmbedding`, `EfficientVectorSpace`, `canonicalEfficientEmbedding`, `eq_pos_smul_sub`, `affineExtend`, `linearExtend`, `EfficientEmbedding.equiv` (Section 4.1) |
| [`PositiveCone.lean`](Papers/arxiv_2102_06898/PositiveCone.lean) | `IsLinearPreorder`, `pointedConeEquivLinearPreorder`, `positiveCone`, `le_iff_sub_mem_positiveCone`, `linearExtension`, `preorderInduced`, `mixturePreorderEquivPositiveCone`, `isMultiRep_iff_positiveCone_eq_iInter` (Section 4.1) |
| [`ConeCharacterization.lean`](Papers/arxiv_2102_06898/ConeCharacterization.lean) | `IsAlgebraicallyClosed`, `weakTopology`, `mixDim_eq_rank`, `isMixtureContinuous_iff_isAlgebraicallyClosed`, `hasMultiRep_iff_isWeaklyClosed` (Proposition 4.1) |
| [`Axioms.lean`](Papers/arxiv_2102_06898/Axioms.lean) | Aumann continuity (Section 2, Aumann continuity note), Lemma A.1 (i)–(iii), Remark A.2, `isArchimedeanDom_iff_isVNMArchimedean`, `Ar → SD → CD` (Section 3.1, Appendix A) |
| [`ArchimedeanFaces.lean`](Papers/arxiv_2102_06898/ArchimedeanFaces.lean) | `WeaklyDominates` equivalence (Lemma C.1), `smallestFace`, `RegularFace`, `ArchimedeanClass`, `archimedeanClassOrderIsoRegularFaceDual`, Proposition B.1 (i)–(iv), Section 3.1 (a)–(c) |
| [`PointwiseFinsupp.lean`](Papers/arxiv_2102_06898/PointwiseFinsupp.lean) | `FinsuppPointwise` (Examples 3.1 and 3.2) |
| [`LexFinsupp.lean`](Papers/arxiv_2102_06898/LexFinsupp.lean) | `LexFinsupp` (Example 3.3) |
| [`DimensionTransfer.lean`](Papers/arxiv_2102_06898/DimensionTransfer.lean) | `exists_mixturePreorder_of_mixDim_eq` (Remark 3.4), `mixDim_Ioo`, `mixDim_stdSimplex_finite`, `aleph0_lt_mixDim_probabilityMeasure` (Section 2.1) |
| [`FiniteDimProperness.lean`](Papers/arxiv_2102_06898/FiniteDimProperness.lean) | `nonempty_relativeAlgebraicInterior_of_finiteDimensional`, `finite_mixDim_imp_hasSingletonDomination`, `finite_mixDim_isMixtureContinuous_imp_hasMultiRep`, `mixDim_probabilityMeasure_finite`, `finite_probabilityMeasure_isMixtureContinuous_imp_hasMultiRep` (Section 2.1) |
| [`KleeCone.lean`](Papers/arxiv_2102_06898/KleeCone.lean) | `kleeCone`, `isAlgebraicallyClosed_kleeCone`, `not_isClosed_kleeCone_of_locallyConvex`, `not_isWeaklyClosed_kleeCone` (Example 4.3), Proposition 4.2, Theorem 2.2, Theorem 2.1 |
| [`CountableDim.lean`](Papers/arxiv_2102_06898/CountableDim.lean) | `isWeaklyClosed_of_finiteDimensional`, `isWeaklyClosed_of_isAlgebraicallyClosed_of_countable_rank` (Proposition 4.4), Theorem 2.3 |
| [`DominationExamples.lean`](Papers/arxiv_2102_06898/DominationExamples.lean) | `ComboMixture` (Example 3.6), `NormBallSpace` & `NormBallSeq` (Example 3.7), `prop_dim` (Proposition 3.5) |
| [`CountableDomination.lean`](Papers/arxiv_2102_06898/CountableDomination.lean) | `RelativeAlgebraicInterior`, `IsCofinalIn`, Proposition 4.5, `kantorovich_extension` (Theorem 4.6), `RealSeq` (Example 4.7), Theorem 2.4, Remark 4.8 / Corollary 4.9 |
| [`WeakTopology.lean`](Papers/arxiv_2102_06898/WeakTopology.lean) | `mixtureWeakTopology`, `HasContinuousMultiRep` (`CMR`), `IsOrderContinuous` (`Con`), `IsOrderClosed` (`Cl`), Remark 2.6, Lemma 4.10, Lemma C.2, Remark 4.13 |
| [`KleeExample2.lean`](Papers/arxiv_2102_06898/KleeExample2.lean) | `Klee2Space`, `klee2PositiveCone`, `klee2EfficientEmbedding`, `klee2Space_le_iff_klee2` (Example 4.12), `klee2_isOrderContinuous`, `klee2_not_isOrderClosed`, `exists_isOrderContinuous_weak_not_isOrderClosed_weak` (Proposition 4.11) |
| [`TheoremTop.lean`](Papers/arxiv_2102_06898/TheoremTop.lean) | `upperContour`, `lowerContour`, `not_forall_countable_contour_mixDim_imp_hasCountableDomination` (Section 3.2), `exists_isMixtureContinuous_not_isOrderContinuous_weak`, `theorem_top` (Theorem 2.5) |
| [`StrictMultiRep.lean`](Papers/arxiv_2102_06898/StrictMultiRep.lean) | Proposition 5.1, Lemma 5.3, `noStrictPreorder` (Example 5.4), Proposition 5.2 (i)–(ii) |
| [`Uniqueness.lean`](Papers/arxiv_2102_06898/Uniqueness.lean) | `pointwiseTopology`, `closure_cone_eq_monotone`, `closure_cone_eq_iff_same_preorder` (Proposition 5.5) |

## Formalization Notes

- **Example 3.3 (`LexFinsupp.hasSingletonDomination_iff`)**: In Example 3.3, the source paper
  allows `S = ∅` when stating that `Ar` holds if and only if `|S| ≤ 1`, while stating that `SD`
  holds if and only if `S` has a minimal element. At the empty-index boundary `S = ∅`,
  `LexFinsupp Empty` is a singleton and satisfies `SD` vacuously, even though `Empty` has no
  minimal element. The formalization adds the `IsEmpty S` disjunct (`IsEmpty S ∨ ∃ s₀, ∀ s, s₀ ≤ s`)
  and makes the total order on `S` explicit via `[LinearOrder S]`.
- **Relative algebraic interior (Section 4.2.3)**: `RelativeAlgebraicInterior` uses the standard
  translation-invariant condition `v + w ∈ affineSpan ℝ S` (cleaning up a minor prose typo in
  Section 4.2.3); equivalence with the `[0, 1]`-interval formulation on pointed cones is proved in
  `mem_relativeAlgebraicInterior_pointedCone_Icc_iff`.
- **Corollary 4.9 proof cleanup**: In constructing the countable cofinal subset of the positive
  cone, the formalization uses positive sums `x_i + y_i` (avoiding a minor sign typo in the source
  proof of Corollary 4.9).

## Build Verification

```bash
lake build
```
