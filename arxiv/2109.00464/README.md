# Formalization of `arxiv-2109.00464`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Claudio Heinrich-Mertsching and Tobias
Fissler, *"Is the mode elicitable relative to unimodal distributions?"* (*Biometrika* 2022;
`arXiv:2109.00464v2`, `paper_arxiv_v2.tex`).

## Formalization Notes

All core elicitability and identifiability results of the paper (Theorem 1, Lemma 2, Lemma 4,
Lemma 5, Theorem 6, and all superclass/smooth corollaries) hold unconditionally under standard Lean
axioms. Two formal defects appear in Section 2's auxiliary Fubini statement and notation
(`lines 244–252`); both are documented, disproved under standard Lean axioms, and cleanly amended
below.

---

### Note 1a — Shadowed `x`-Section Variable Binding

1. **Source location**: `paper_arxiv_v2.tex`, Section 2, line 244:
   > Recall that for $A \subseteq \R^2$ the $x$-section for $x \in \R$ is defined as
   > `A^x := \{y \in \R\,:\, \text{there is an } x\in\R \text{ such that }(x,y)\in A\}.`

2. **Counterexample & statement discrepancy**: Binding `"there is an x \in \R"` inside the set
   comprehension shadows the free parameter `x`, collapsing `A^x` to the second coordinate
   projection `{y ∈ ℝ | ∃ x' ∈ ℝ, (x', y) ∈ A}` (`Prod.snd '' A`) rather than the vertical slice
   `{y ∈ ℝ | (x, y) ∈ A}` (`Prod.mk x ⁻¹' A`). On the diagonal `A := {(x, y) ∈ ℝ × ℝ | x = y}`,
   `A` is measurable and `(volume.prod volume) A = 0`, and every true vertical slice `{x}` has
   Lebesgue measure zero, yet the shadowed section equals `Set.univ` and has infinite Lebesgue
   measure (`≠ 0`) for every `x : ℝ`.

3. **Lean 4 counterexample and formalization**:
   - Definition: `Papers.arxiv_2109_00464.shadowedSection` in `Papers/arxiv_2109_00464/NullFubini.lean`
   - Counterexample theorem: `Papers.arxiv_2109_00464.erratum_shadowedSection_counterexample` in
     `Papers/arxiv_2109_00464/NullFubini.lean` (proving measurability and product-nullity of `A`,
     nullity of every true vertical slice `Prod.mk x ⁻¹' A = {x}`, and `shadowedSection A x =
     Set.univ` with `volume (shadowedSection A x) ≠ 0` for all `x`).

4. **Amended formalization**:
   All downstream section arguments (`badSet_null_of_lemma_first`, `lemma_second_smooth`,
   `lemma_second`, and `NullFubini.lean`) use the unshadowed vertical fiber `Prod.mk x ⁻¹' A` and
   horizontal fiber `(fun x ↦ (x, y)) ⁻¹' A`.

---

### Note 1b — Missing Null-Measurability Hypothesis in Fubini's Theorem for Null Sets

1. **Source location**: `paper_arxiv_v2.tex`, Section 2,
   Theorem 3, lines 245–252:
   > For any $A \subseteq \R^2$ the following statements are equivalent:
   > 1. $A$ is a null set with respect to the Lebesgue measure on $\R^2$.
   > 2. $A^x$ is a null set with respect to the Lebesgue measure on $\R$ for Lebesgue almost all
   >    $x \in \R$.

2. **Counterexample & statement discrepancy**: Without assuming measurability (or null measurability) of
   `A`, `(2) ⇒ (1)` is false under standard Lean axioms (and does not even depend on the Continuum
   Hypothesis or Martin's Axiom). Because the Borel `σ`-algebra on `ℝ × ℝ` is countably generated,
   there are at most continuum (`𝔠`) Borel product-null sets in `ℝ × ℝ`. Well-ordering the Borel
   product-null sets in an ordinal of cardinality `≤ 𝔠` and selecting by transfinite recursion one
   point `(x_α, y_α)` outside the `α`-th Borel null set with `x_α` distinct from all previously
   chosen `x`-coordinates (possible because every Borel null set has null `x`-sections a.e., and any
   co-null set in `ℝ` has cardinality `𝔠`) yields a set `A ⊆ ℝ × ℝ` every one of whose vertical
   `x`-sections is a subsingleton (hence Lebesgue null), yet `A` is contained in no Borel
   product-null set, so `(volume.prod volume) A ≠ 0` (equivalently `A` is not Lebesgue
   product-null). Notice that Sierpiński's graph / CH counterexamples refuting the unmeasurable
   Fubini claim are classical in set theory; the argument above settles the statement unconditionally
   under standard Lean axioms.

3. **Lean 4 counterexample and formalization**:
   - Existence theorem: `Papers.arxiv_2109_00464.exists_nonNull_all_xSections_subsingleton` in
     `Papers/arxiv_2109_00464/NullFubini.lean`
   - Exact negation of the unmeasurable equivalence:
     `Papers.arxiv_2109_00464.erratum_fubini_null_false_without_measurability` in
     `Papers/arxiv_2109_00464/NullFubini.lean`

4. **Sharp amended theorem**:
   - `Papers.arxiv_2109_00464.null_prod_iff_ae_section_null_of_nullMeasurableSet`: proves
     `(volume.prod volume) A = 0 ↔ ∀ᵐ x ∂volume, volume (Prod.mk x ⁻¹' A) = 0` under the sharp
     hypothesis `NullMeasurableSet A (volume.prod volume)` (Lebesgue measurability in `ℝ × ℝ`),
     together with Borel specialization `null_prod_iff_ae_section_null_of_measurableSet` and
     symmetric `y`-section results (`null_prod_iff_ae_ySection_null_of_nullMeasurableSet`,
     `null_prod_iff_ae_ySection_null_of_measurableSet`, `ae_ySection_null_of_prod_null`).
   - All applications in `lemma_second_smooth` construct explicitly Borel `MeasurableSet` error sets
     (`badSet_null_of_lemma_first`), so the amended theorem applies validly throughout the paper's
     proofs.

## Source & Attribution

- **Title**: *Is the mode elicitable relative to unimodal distributions?*
- **Author(s)**: Claudio Heinrich-Mertsching, Tobias Fissler
- **Copyright**: Copyright © 2021 Claudio Heinrich-Mertsching, Tobias Fissler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00464v2 (`arXiv:2109.00464v2`, `paper_arxiv_v2.tex`); DOI: https://doi.org/10.1093/biomet/asab065; Biometrika, Volume 109, Issue 4, December 2022, Pages 1157-1164
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

- **Shared library (`PaperLib.Statistics.Estimation.Elicitability`)**:
  - `PaperLib/Statistics/Estimation/Elicitability/Defs.lean`: scoring consistency
    (`PaperLib.Statistics.IsConsistent`, `PaperLib.Statistics.IsStrictlyConsistent`,
    `PaperLib.Statistics.IsElicitable`), strict identification functions
    (`PaperLib.Statistics.IsStrictlyIdentifiable`, `PaperLib.Statistics.IsIdentifiable`), Osband's
    convex-level-sets principle, mode sets (`PaperLib.Statistics.modeSet`), Khintchine unimodality
    (`PaperLib.Statistics.IsUnimodal`), strict unimodality (`PaperLib.Statistics.IsStrictlyUnimodal`),
    characterization via strict monotonicity / antitonicity on continuous probability densities, and
    singleton mode identification.
  - `PaperLib/Statistics/Estimation/Elicitability/Basic.lean`: interval-integral vanishing and
    Radon–Nikodym recovery criteria
    (`PaperLib.MeasureTheory.ae_eq_zero_restrict_Ioi_of_forall_intervalIntegral_eq_zero`,
    `PaperLib.MeasureTheory.ae_eq_zero_restrict_Iio_of_forall_intervalIntegral_eq_zero`,
    `PaperLib.MeasureTheory.ae_eq_zero_restrict_Ioo_of_dense_intervalIntegral_eq_zero`), local
    integrability from Gaussian-weighted integrability, Gaussian unimodality and mean benchmarks,
    and smooth strictly unimodal uniform approximants (`PaperLib.Statistics.smoothUnimodalApprox`)
    with Gaussian domination and dominated convergence.
- **Paper modules (`Papers.arxiv_2109_00464`)**:
  - `Papers/arxiv_2109_00464/NullFubini.lean`: repaired Fubini null-set equivalence for
    null-measurable and Borel subsets of `ℝ × ℝ`, plus disproofs under standard Lean axioms of
    Formalization Notes 1a and 1b.
  - `Papers/arxiv_2109_00464/ScoringConsistency.lean`: density class hierarchy
    (`smoothStrictlyUnimodalDensities`, `strictlyUnimodalContDensities`, `continuousDensities`,
    `unimodalDensities`, `uniqueGlobalMaxDensities`, `allLebesgueDensities`), inclusion and
    separation witnesses, local `y`-integrability, Lemmas 2, 4, and 5 (`lemma_first`,
    `lemma_second`, `lemma_third` and smooth counterparts), non-elicitability of `modeSet`
    (`mode_not_elicitable_smoothUnimodal`, `mode_not_elicitable_unimodal`, superclass corollaries),
    and positive Gaussian benchmark (`mode_isElicitable_gaussian`).
  - `Papers/arxiv_2109_00464/Identifiability.lean`: slice vanishing of strict identification
    functions, non-identifiability of `modeSet` (`mode_not_identifiable_smoothUnimodal`,
    `mode_not_identifiable_unimodal`, superclass corollaries), and positive Gaussian benchmark
    (`mode_isIdentifiable_gaussian`).
