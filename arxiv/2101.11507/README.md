# Formalization of arXiv:2101.11507v1 — *Compact groups with a set of positive Haar measure satisfying a nilpotent law*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Alireza Abdollahi and Meisam Soleimani Malekan, *Compact groups with a set of positive Haar measure satisfying a nilpotent law*, Mathematical Proceedings of the Cambridge Philosophical Society ([arXiv:2101.11507v1](https://arxiv.org/abs/2101.11507), [DOI:10.1017/S0305004121000542](https://doi.org/10.1017/S0305004121000542))
- **Source**: `main.tex` (`arXiv:2101.11507v1`)
- **Root umbrella**: `Papers/arxiv-2101.11507.lean` (`Papers.arxiv_2101_11507`)
- **Shared `PaperLib` prerequisites**:
  - `PaperLib.MeasureTheory.Group.MultiTranslate`
- **Shared `TauCeti` foundations**:
  - `TauCeti.MeasureTheory.Measure.Haar.Unique`

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Compact groups with a set of positive Haar measure satisfying a nilpotent law*
- **Author(s)**: Alireza Abdollahi, Meisam Soleimani Malekan
- **Copyright**: Copyright © 2021 Alireza Abdollahi, Meisam Soleimani Malekan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11507 (`arXiv:2101.11507v1`); DOI: https://doi.org/10.1017/S0305004121000542; arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None. The general $k$-step Martino–Tointon–Valiunas–Ventura question (Question 1.1, open for $k \ge 3$) is canonically defined in `PaperLib.MeasureTheory.Group.MultiTranslate` (`TopologicalGroup.NilpotentLawQuestionFor`, `TopologicalGroup.NilpotentLawQuestion`) and proved unconditionally for $k = 0$ and $k = 1$ (Hofmann–Russo) in `PaperLib.MeasureTheory.Group.MultiTranslate` and for $k = 2$ (`Papers.arxiv_2101_11507.nilpotentLawQuestionFor_two`, `Papers.arxiv_2101_11507.nilpotentLawQuestion_two`) in this formalization.

## Mathematical Overview & Highlights

All paper-specific declarations live inside `namespace Papers.arxiv_2101_11507`.

1. **Normalized Compact Haar Probability & Multi-Translate Overlap (`PaperLib/MeasureTheory/Group/MultiTranslate.lean`, `TwoStepNilpotentLaw.lean`)**:
   - Uses normalized Haar probability measure on compact topological groups (`MeasureTheory.Measure.haarProbMeasure` and measurability-free `TopologicalGroup.haarProbMeasure` directly over `borel G`, avoiding any second-countability restriction when forming finite powers `Fin (k + 1) → G` or `G × G × G`), with uniqueness among left-invariant Borel probability measures, automatic bi-invariance and inversion-invariance, and `ContinuousMulEquiv` transport.
   - Applies quantitative continuity in measure of finite-mass translates (`μ (E \ g • E) → 0` as `g → 1`) and the Soleimani Malekan–Abdollahi–Ebrahimi simultaneous left- and right-translate intersection positivity theorems to establish Theorem 3.1 (`Papers.arxiv_2101_11507.exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos_of_haar_pos`, `Papers.arxiv_2101_11507.exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos`) for all $k \in \mathbb{N}$.
2. **Twelve-Translate Triple-Commutator Calculus & Subgroup Closure (`CommutatorCalculus.lean`)**:
   - Proves Lemma 2.1 (`Papers.arxiv_2101_11507.invComm_invComm_eq_one_of_twelve_translates` and `Papers.arxiv_2101_11507.leftIteratedInvComm_two_eq_one_of_twelve_translates`) over arbitrary groups $G$ for `[a, b] = a⁻¹ * b⁻¹ * a * b` (`Group.invComm`), using all twelve triple-commutator translate identities.
   - Proves `Papers.arxiv_2101_11507.isNilpotent_and_nilpotencyClass_le_two_closure_of_forall_invComm_eq_one`: if `[[g₁, g₂], g₃] = 1` for all `g₁, g₂, g₃ ∈ U`, triple induction over `Subgroup.closure U` shows every `[a, b]` with `a, b ∈ Subgroup.closure U` centralizes `Subgroup.closure U`, so `Subgroup.closure U` is nilpotent of nilpotency class at most $2$.
   - Certifies non-abelian non-vacuity in $\mathrm{GL}_3(\mathbb{F}_2)$ (`Papers.arxiv_2101_11507.exists_noncommuting_twelve_translates_gl3_zmod2`) and 11-of-12 hypothesis sharpness in $\mathrm{GL}_2(\mathbb{F}_2)$ (`Papers.arxiv_2101_11507.exists_eleven_of_twelve_translates_ne_one_gl2_zmod2`).
3. **Main $2$-Step Nilpotent Compact Group Theorem (`TwoStepNilpotentLaw.lean`)**:
   - Proves Theorem 3.2 both for `TopologicalGroup.haarProbMeasure (G × G × G)` (`Papers.arxiv_2101_11507.exists_isOpen_nilpotent_class_le_two_subgroup_of_haarProbMeasure_pos`) and for any Borel Haar measure `μ` on `G × G × G` (`Papers.arxiv_2101_11507.exists_isOpen_nilpotent_class_le_two_subgroup_of_haar_pos`), positively resolving Question 1.1 at $k = 2$ (`Papers.arxiv_2101_11507.nilpotentLawQuestionFor_two`, `Papers.arxiv_2101_11507.nilpotentLawQuestion_two`), and establishes invariance under Mathlib's `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹` commutator convention (`Papers.arxiv_2101_11507.exists_isOpen_nilpotent_class_le_two_subgroup_of_bracket_haarProbMeasure_pos`).
4. **Intended-Domain Joint Non-Vacuity & Hausdorff Sharpness (`HeisenbergWitness.lean`, `TwoStepNilpotentLaw.lean`)**:
   - Constructs the compact Hausdorff benchmark group `Papers.arxiv_2101_11507.TwoStepCompactWitnessGroup := Multiplicative (AddCircle (1 : ℝ)) × (ℕ → Papers.arxiv_2101_11507.heisenbergF2Subgroup) × (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ` and proves jointly (`Papers.arxiv_2101_11507.twoStepCompactWitnessGroup_joint_nonvacuity`) that it is infinite, not totally disconnected (so the profinite theorem does not apply), not nilpotent, has normalized Haar measure $0$ on its $1$-step commuting-pair locus (so Hofmann–Russo $k = 1$ does not apply), has strictly positive normalized Haar measure on its $2$-step nilpotent locus, and admits via Theorem 3.2 a proper open non-abelian subgroup $H < \top$ of **exact** nilpotency class $2$.
   - Constructs `Papers.arxiv_2101_11507.IndiscreteGL2F2` equipping $\mathrm{GL}_2(\mathbb{F}_2)$ with the indiscrete topology $\top$ to prove that the standing Hausdorff hypothesis (`[T2Space G]`, line 65) cannot be omitted (`Papers.arxiv_2101_11507.indiscreteGL2F2_twoStepNilpotentLocus_pos_and_no_open_nilpotent`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Compact Haar probability $\mathbf{m}_G$, Question 1.1, $k = 1$ background, and $k = 2$ answer (lines 65–75) | `PaperLib/MeasureTheory/Group/MultiTranslate.lean`, `TwoStepNilpotentLaw.lean` | `MeasureTheory.Measure.haarProbMeasure`, `TopologicalGroup.haarProbMeasure`, `MeasureTheory.Measure.eq_haarProbMeasure_of_isMulLeftInvariant`, `TopologicalGroup.nilpotentLawLocus`, `TopologicalGroup.NilpotentLawQuestionFor`, `TopologicalGroup.NilpotentLawQuestion`, `TopologicalGroup.nilpotentLawQuestion_one`, `Papers.arxiv_2101_11507.nilpotentLawQuestionFor_two`, `Papers.arxiv_2101_11507.nilpotentLawQuestion_two` |
| Sec. 2, Lemma 2.1 & Remark (lines 83–117) | `CommutatorCalculus.lean` | `Papers.arxiv_2101_11507.invComm_invComm_eq_one_of_twelve_translates`, `Papers.arxiv_2101_11507.leftIteratedInvComm_two_eq_one_of_twelve_translates`, `Papers.arxiv_2101_11507.exists_noncommuting_twelve_translates_gl3_zmod2`, `Papers.arxiv_2101_11507.exists_eleven_of_twelve_translates_ne_one_gl2_zmod2` |
| Sec. 3, Theorem 3.1 (lines 121–137) | `PaperLib/MeasureTheory/Group/MultiTranslate.lean`, `TwoStepNilpotentLaw.lean` | `MeasureTheory.exists_isOpen_symm_haar_inter_iInter_mul_singleton_pos`, `TopologicalGroup.exists_isOpen_symm_haarProbMeasure_inter_iInter_mul_singleton_pos`, `Papers.arxiv_2101_11507.exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos_of_haar_pos`, `Papers.arxiv_2101_11507.exists_isOpen_haarProbMeasure_inter_iInter_mul_singleton_pos` |
| Sec. 3, Theorem 3.2 & class-$2$ closure (lines 139–158) | `CommutatorCalculus.lean`, `TwoStepNilpotentLaw.lean`, `HeisenbergWitness.lean` | `Papers.arxiv_2101_11507.isNilpotent_and_nilpotencyClass_le_two_closure_of_forall_invComm_eq_one`, `Papers.arxiv_2101_11507.twoStepNilpotentLocus`, `Papers.arxiv_2101_11507.exists_isOpen_nilpotent_class_le_two_subgroup_of_haarProbMeasure_pos`, `Papers.arxiv_2101_11507.exists_isOpen_nilpotent_class_le_two_subgroup_of_haar_pos`, `Papers.arxiv_2101_11507.exists_isOpen_nilpotent_class_le_two_subgroup_of_bracket_haarProbMeasure_pos`, `Papers.arxiv_2101_11507.twoStepCompactWitnessGroup_joint_nonvacuity`, `Papers.arxiv_2101_11507.indiscreteGL2F2_twoStepNilpotentLocus_pos_and_no_open_nilpotent` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2101.11507/CommutatorCalculus.lean` | 442 |
| `Papers/arxiv-2101.11507/HeisenbergWitness.lean` | 708 |
| `Papers/arxiv-2101.11507/TwoStepNilpotentLaw.lean` | 538 |
| `Papers/arxiv-2101.11507.lean` | 89 |
| **Total (`Papers/arxiv-2101.11507*`)** | **1,777** |
