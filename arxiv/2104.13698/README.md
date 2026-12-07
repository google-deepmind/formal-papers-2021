# $\mathsf{PFA}$ and $\omega_1$-Free Compact Spaces (`arXiv:2104.13698v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alan Dow and Klaas Pieter Hart, *"$\mathsf{PFA}$ and $\omega_1$-free compact spaces"*, `arXiv:2104.13698v3` (*Acta Mathematica Hungarica*, 2022, DOI: `10.1007/s10474-021-01197-9`).

## Source & Attribution

- **Title**: *$\mathsf{PFA}$ and $\omega_1$-free compact spaces*
- **Author(s)**: Alan Dow, Klaas Pieter Hart
- **Copyright**: Copyright © 2021 Alan Dow, Klaas Pieter Hart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13698 (`arXiv:2104.13698`, version `arXiv:2104.13698v3`); DOI: https://doi.org/10.1007/s10474-021-01197-9; Acta Mathematica Hungarica (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Juhász asked whether every compact Hausdorff space is either first-countable or contains a non-trivial (injective) converging $\omega_1$-sequence. Dow and Hart establish two complementary results:

1. **Failure of $\mathsf{MA} + (\mathfrak{c} = \aleph_2)$ (Section 2)**: Using Dow's compactum from generalized side-condition forcing (Dow 2016, Corollary 5.5), there is a model of $\mathrm{ZFC} + \mathsf{MA} + (\mathfrak{c} = \aleph_2)$ containing a compact Hausdorff space of countable tightness that is both $\omega_1$-free and not first-countable, showing that $\mathsf{MA} + (\mathfrak{c} = \aleph_2)$ does not imply Juhász's dichotomy.
2. **Dichotomy under $\mathsf{PFA}$ (Section 3, Theorem 1)**: Assuming the Proper Forcing Axiom ($\mathsf{PFA}$), every compact Hausdorff space either contains an injective converging $\omega_1$-sequence or is first-countable. Since $\mathsf{PFA}$ also implies $\mathsf{MA} + (\mathfrak{c} = \aleph_2)$, Juhász's dichotomy is an exclusive dichotomy under $\mathsf{PFA}$ and is both consistent with and independent of $\mathrm{ZFC} + \mathsf{MA} + (\mathfrak{c} = \aleph_2)$.

## Module Map

All paper-specific declarations reside inside `namespace Papers.arxiv_2104_13698` across the modules in `Papers/arxiv_2104_13698/`:

| Module | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2104_13698/Defs.lean` | Section 1 (lines 126–147); Section 3 forcing poset $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ (lines 248–258), Definition 6, remarks (lines 308–366), and witnesses | `FnOmegaOneTwo`, `tendsto_omegaOne_iff_eventually_mem_closure`, `dichotomy_exclusive_of_firstCountableTopology`, `IsPseudointersection`, `TendstoCofinite`, `IsUltraFrechet`, `IsForcedCountablyTight`, `IsForcedUltraFrechet`, `IsForcedFreeConvUltrafilter`, `isUltraFrechet_iff_forall_free_ultrafilter_of_compactSpace`, `tendstoCofinite_of_isPseudointersection`, `IsForcedCountablyTight.isCountablyTight`, `IsForcedUltraFrechet.isUltraFrechet`, `IsForcedUltraFrechet.of_firstCountableTopology`, `cantorSpace_isUltraFrechet_and_isForcedUltraFrechet`, `exists_isForcedFreeConvUltrafilter_cantorSpace` |
| `Papers/arxiv_2104_13698/MartinsAxiomCounterexample.lean` | Section 2, *"$\mathsf{MA}$ is not enough"* (lines 161–198) | `not_firstCountableTopology_of_dense_isInitiallyOmegaOneCompact`, `isOmegaOneFree_of_dense_firstCountable_isInitiallyOmegaOneCompact`, `dow_compactum_not_firstCountable_and_isOmegaOneFree`, `not_isModelFirstCountable_of_isModelDowCompactum`, `isModelOmegaOneFree_of_isModelDowCompactum`, `exists_genericExtension_ma_continuum_aleph_two_counterexample`, `exists_countable_model_ma_continuum_aleph_two_counterexample`, `exists_countable_model_ma_continuum_aleph_two_not_juhasz_dichotomy` |
| `Papers/arxiv_2104_13698/SeparableReduction.lean` | Section 3, Lemmas 2–5 and post-Lemma-5 $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ cardinality/weight/block-coding remarks (lines 214–303, 443–445) | `isCountablyTight_of_compact_isOmegaOneFree`, `exists_isClosed_separable_point_not_isCountablyGenerated`, `exists_isClosed_separable_not_firstCountable`, `sequentialSpace_of_pfa_isOmegaOneFree`, `card_le_continuum_of_pfa_separable_isOmegaOneFree`, `isForcedCompact_fnOmegaOneTwo_of_pfa`, `exists_fnOmegaOneTwo_bvSurjection_of_card_le_continuum`, `topologicalWeight_le_continuum_of_pfa_separable_isOmegaOneFree`, `exists_isTopologicalBasis_bvSurjection_of_pfa` |
| `Papers/arxiv_2104_13698/UltraFrechetPreservation.lean` | Section 3, Lemma 7 and post-Lemma-7 preservation remarks (lines 326–418) | `tendsto_of_isLuzinFamily_tendsto`, `not_isOmegaOneFree_of_isLuzinFamily_tendsto`, `isForcedCountablyTight_of_pfa`, `isForcedCountablyTight_fnOmegaOneTwo_of_pfa`, `isForcedUltraFrechet_fnOmegaOneTwo_of_pfa`, `isUltraFrechet_of_pfa`, `isForcedSeparable_of_separableSpace`, `isForcedNotFirstCountable_of_not_firstCountableTopology` |
| `Papers/arxiv_2104_13698/CrossIntersectingStep.lean` | Section 3, Lemma 8 (lines 420–535) | `tendsto_of_nonempty_inter_cross`, `not_isOmegaOneFree_of_nonempty_inter_cross`, `isForcedFreeConvUltrafilter_of_isForcedCompact`, `exists_converging_omegaOne_seq_of_ultraFrechet` |
| `Papers/arxiv_2104_13698/MainResult.lean` | Abstract (lines 83–86), Introduction (lines 112–119), Section 3 Theorem 1 (lines 204–212), and domain branch witnesses | `firstCountableTopology_of_pfa_isOmegaOneFree`, `frechetUrysohnSpace_of_pfa_isOmegaOneFree`, `exists_converging_omegaOne_seq_or_firstCountableTopology_of_pfa`, `firstCountableTopology_or_exists_converging_omegaOne_seq_of_pfa`, `firstCountableTopology_iff_isOmegaOneFree_of_pfa`, `xor_exists_converging_omegaOne_seq_firstCountableTopology_of_pfa`, `pfa_implies_ma_continuum_aleph_two_and_juhasz_dichotomy`, `unitInterval_firstCountable_and_isOmegaOneFree`, `cantorSpace_firstCountable_and_isOmegaOneFree`, `onePoint_omegaOne_converging_seq_and_not_firstCountable`, `onePoint_omegaOne_not_isUltraFrechet` |

## Shared `PaperLib` Foundations

Reusable paper-independent cardinal-invariant, forcing, and topological prerequisites added in `PaperLib`:

- `PaperLib.Topology.Cardinal.OmegaOneFree`: $\omega_1$-free spaces (`TopologicalSpace.IsOmegaOneFree`), initially $\omega_1$-compact spaces (`TopologicalSpace.IsInitiallyOmegaOneCompact`), dense-subspace first-countability reflection, and sequential-closure cardinality bounds (proved under standard Lean axioms).
- `PaperLib.Topology.Cardinal.ConvergentFreeSeq`: countable $\pi$-character free-sequence convergence, counterexample spaces, and the Juhász–Szentmiklóssy and Balogh theorems.
- `PaperLib.Topology.Cardinal.ForcedGroundTopology`: Boolean-valued ground-base extension topologies, $\omega$-closed preservation of countable compactness, ground-open separation of closed initial segments of forced $\omega_1$-embeddings, and Dow's non-compactness embedding theorem.
- `PaperLib.Topology.Cardinal.ModelDowCompactum`: internal topological invariants in transitive $\mathrm{ZFC}$ models (`ZFClass`) and Dow's $\mathsf{MA} + (\mathfrak{c} = \aleph_2)$ compactum consistency theorem.
- `PaperLib.SetTheory.Forcing.LuzinSubfamily`: Luzin families, the Dow–Shelah ccc Luzin-subfamily poset, and proper two-step iterations of $\omega$-closed posets with forced ccc second stages (proved under standard Lean axioms).
- `PaperLib.SetTheory.Forcing.CrossIntersectingPoset`: Boolean-valued mod-finite non-separation of $\omega_1$-indexed pairs of subsets of $\mathbb{N}$ and Todorčević's proper two-step cross-intersecting forcing theorem.

## Formalization Notes

None.

## Conditional Hypotheses

- **Explicit set-theoretic hypotheses (not kernel axioms):**
  - `Forcing.ProperForcingAxiom.{u}` (`PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom`) — passed explicitly as `hpfa` to every Section 3 theorem assuming $\mathsf{PFA}$.
