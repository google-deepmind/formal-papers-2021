# An Equational Approach to Enriched Distributivity (`arXiv:2112.13290v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An equational approach to enriched distributivity*
- **Author(s)**: Adriana Balan, Alexander Kurz
- **Copyright**: Copyright © 2021 Adriana Balan, Alexander Kurz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13290 (`arXiv:2112.13290`, version formalized: `arXiv:2112.13290v1`); Revue Roumaine de Mathématiques Pures et Appliquées 66:3–4, 577–596 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, examples, remarks, lemmas, propositions, theorems, and corollaries of Sections 1–3 of `arXiv:2112.13290v1` (`main.tex`), all proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms, zero conjectures, and zero `sorry`s. Two discrepancies in `arXiv:2112.13290v1` (a typographical error in Eq. `(8)` and the missing integrality hypothesis for cocompleteness of the unit $\Omega$-category $\mathbb{1}$) are documented with formal counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Shared Foundations Reused

Paper-independent mathematical carriers and foundational theorems are formalized in reusable `PaperLib` modules:

- `PaperLib.Order.MultiplicativeLattice.Basic` (`IsIntegral`, `IsQuantale`, right residuation `⇨ᵣ`)
- `PaperLib.Order.Lattice.IteratedOrdinalSum` (`PentagonN5`)
- `PaperLib.Algebra.Universal.DuallyBrouwerian` (`DiamondM3`)
- `PaperLib.Order.CompleteLattice.CompletePrime`
- `PaperLib.CategoryTheory.Enriched.QuantaleEnriched` (`Downset`, `Upset`, `DiscreteV`, `yonedaV`, `coYonedaV`, `downClosure`, `downsetMap`, `downsetMul`, `IsEnrichedAdjunction`, Isbell polarity)
- `PaperLib.CategoryTheory.Enriched.QuantaleCocomplete` (`IsWeightedColimit`, `IsWeightedLimit`, `IsEnrichedCocomplete`, `supV`, `infV`, `tensorV`, `cotensorV`, `completeLatticeOfEnrichedCocomplete`, `IsEnrichedContinuous`, `IsEnrichedCocontinuous`, `IsbellCompletion`)
- `PaperLib.CategoryTheory.Enriched.QuantaleModule` (`QuantaleModule`, `QuantaleModuleHom`, `quantaleModuleSelf`, `quantaleModuleDownset`, `quantaleModuleFun`)

## Paper Modules (`namespace Papers.arxiv_2112_13290`)

| Module | Source Coverage (`arXiv:2112.13290v1`) | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2112_13290.lean](Papers/arxiv_2112_13290/) | Root paper export | Re-exports all six paper modules below |
| [QuantaleExamples.lean](Papers/arxiv_2112_13290/QuantaleExamples.lean) | Example 2.1 (`ex:quantales`(1)–(4)), `Fin 3` classification, Example 3.11 $M_3$ residuation table | `BoolQuantale`, `LawvereQuantale`, `Heyting3`, `Sugihara3`, `Lukasiewicz3`, `fin3_quantale_classification`, `QuantaleM3`, `QuantaleN5` |
| [EnrichedCategoryExamples.lean](Papers/arxiv_2112_13290/EnrichedCategoryExamples.lean) | Examples 2.2–2.4, Remark 2.5, Eq. `(7)`, Eq. `(8)` (with Erratum 1), Eqs. `(9)`–`(12)`, Example 2.8 (`1` vs `1_⊤` with Erratum 2, `D A`, Isbell tight span) | `boolEnrichedCategoryEquivPreorderRelation`, `lawvereCategoryEquivGenMetric`, `lukasiewiczSingleton_downClosure_table`, `UnitCat`, `TerminalCat`, `unitCat_isEnrichedCocomplete_iff_isIntegral`, `eq8_literal_typo_counterexample`, `eq8_repaired_isQuantaleModule`, `freeCocontinuousLift`, `isbellCompletion_lawvere_iff` |
| [CompletelyDistributive.lean](Papers/arxiv_2112_13290/CompletelyDistributive.lean) | Section 3 Definition, Remark 3.2, Example 3.3, Remark 3.4(1)–(3) (projectivity in `V-Sup`, duality & Girard quantales, Lai–Zhang characterization), Boolean totally-below adjunction | `IsCompletelyDistributive`, `IsVCDHom`, `isCompletelyDistributive_iff_isProjectiveInVSup`, `IsCompletelyCodistributive`, `heyting3_not_isCompletelyCodistributive`, `IsGirardQuantale`, `isCompletelyCodistributive_of_isGirardQuantale`, `forall_isCompletelyDistributive_imp_codistributive_iff_isGirardQuantale`, `completelyDistribLattice_of_isCompletelyDistributive`, `IsTotallyBelow`, `isCompletelyDistributive_boolQuantale_iff` |
| [SupTensor.lean](Papers/arxiv_2112_13290/SupTensor.lean) | Remark 3.4(3) sup-lattice tensor `A ⊗_{Sup} V` and `M_3 ⊗_{Sup} V` counterexample | `SupTensor`, `SupTensor.supTensorEquiv`, `SupTensor.supTensor_diamondM3_not_isDistribLattice`, `SupTensor.supTensor_diamondM3_not_isCompletelyDistributive` |
| [EquationalTheory.lean](Papers/arxiv_2112_13290/EquationalTheory.lean) | Section 3.1 free `V`-CD `D U (d A)`, Lemma 3.5, Assumptions (1)–(2), Remark 3.6, Theorem 3.7 (Eqs. `(13)`–`(17)`), Remark 3.8, Corollary 3.9, Remark 3.10 | `FreeVCD`, `freeVCDLift`, `tensor_rightMulResiduation_le_cotensor`, `bot_rightMulResiduation_empty_join_iff_subsingleton`, `equationalCD_of_isCompletelyDistributive`, `isVCD_retract_of_downset`, `downsetInclDiscrete_isVCDHom`, `equationalCD_iff_completelyDistrib_and_cotensor_iSup`, `subsingleton_of_rightMulResiduation_mul` |
| [Counterexamples.lean](Papers/arxiv_2112_13290/Counterexamples.lean) | Section 1 dual adjunction `[-, V] ⊣ [-, V]`, Remark 2.7 lax meets/cotensors, Remark 3.6(2) finite semilinear quantales, Eq. `(19)` comparison, joint non-vacuity, Example 3.11 (`M_3` and `N_5`) | `dualAdjunctionEquiv`, `IsEnrichedCocontinuous.lax_meets_cotensors`, `vsup_hom_not_preserve_cotensor`, `subdirect_chain_assumptions`, `eq19_comparison_of_assumptions`, `vcdConstructiveInequality_of_isCompletelyDistributive`, `ex311_m3_downClosure_tables`, `ex311_m3_not_constructiveIneq`, `ex311_n5_not_constructiveIneq` |
| [Formalization Notes](#formalization-notes) | Statement discrepancies in `arXiv:2112.13290v1` | Formal disproofs and sharp repairs for Eq. `(8)` and `UnitCat V` |

## Formalization Notes

All entries below apply to Adriana Balan and Alexander Kurz, *"An equational approach to enriched distributivity"*, `arXiv:2112.13290v1` (`main.tex`). Both items are verified under the standing assumptions of the preprint, with Lean 4 counterexamples and sharp repairs proved under standard Lean axioms.

### 1. Typographical Misprint in Equation `(8)`

- **Location in `arXiv:2112.13290v1`**: Section 2.4, Eq. `(8)`, `main.tex:665–668`.
- **Printed statement**: The lower-left identity of Eq. `(8)` prints the tensor $\ast$ on the left-hand side:
  $$
  \left(\bigvee_{i \in I} v_i\right) \ast a = \bigwedge_{i \in I} (v_i \triangleright a).
  $$
- **Counterexample under standing assumptions**: Take the two-element Boolean quantale $\Omega = (\mathbf{2}, \land, 1)$ (`BoolQuantale`) acting on itself (`quantaleModuleSelf BoolQuantale`), $I = \{*\}$ (`Unit`), constant family $v_* = \bot$, and $a = \top$. Then $(\bigvee_{i} v_i) \ast a = \bot \ast \top = \bot$, whereas $\bigwedge_{i} (v_i \triangleright a) = \bot \triangleright \top = \top$.
- **Lean disproof**: `Papers.arxiv_2112_13290.eq8_literal_typo_counterexample` in [EnrichedCategoryExamples.lean](Papers/arxiv_2112_13290/EnrichedCategoryExamples.lean).
- **Sharp repair**: Replacing $\ast$ with the cotensor $\triangleright$ on the left-hand side gives $(\bigvee_{i \in I} v_i) \triangleright a = \bigwedge_{i \in I} (v_i \triangleright a)$, proved for every `QuantaleModule V A` in `Papers.arxiv_2112_13290.eq8_repaired_isQuantaleModule` (and `CategoryTheory.QuantaleEnriched.QuantaleModule.iSup_cotensor`).

### 2. Integrality Requirement for Cocompleteness of the Unit $\Omega$-Category $\mathbb{1}$

- **Location in `arXiv:2112.13290v1`**: Section 2.3 footnote (`main.tex:556–559`), Section 2.4 Example 2.8(1) (`main.tex:713`), and Section 3 Example 3.3 (`main.tex:811`).
- **Printed statement**: A commutative quantale $\Omega$ is defined without requiring integrality ($e = \top$, `main.tex:267–268`). The unit $\Omega$-category $\mathbb{1}$ is defined as the one-object $\Omega$-category with hom-object $\mathbb{1}(*, *) = e$ (`main.tex:556–558`), and it is then stated unconditionally that $\mathbb{1}$ is cocomplete (`main.tex:713`) and $\Omega$-completely distributive (`main.tex:811`), alongside the terminal $\Omega$-category $\mathbb{1}_\top = [\mathsf{d}\emptyset, \Omega]$ whose hom-object is $\top$ (`main.tex:718, 810`).
- **Counterexample under standing assumptions**: Over any non-integral commutative unital quantale ($e \neq \top$), the constant presheaf $\varphi : \mathbb{1}^{\mathsf{op}} \to \Omega$ given by $\varphi(*) = \top$ is a valid $\Omega$-downset (since $e \otimes \top = \top \le \top$), yet an enriched supremum $s \in \mathbb{1}$ would force $e = \mathbb{1}(s, *) = [\top, e]$ and hence $\top = \top \otimes e \le e$. In particular, for the non-integral three-element Sugihara quantale `Sugihara3` from Example 2.1(3) (`main.tex:296`, where $e = \frac{1}{2} \neq 1 = \top$), `UnitCat Sugihara3` is not cocomplete.
- **Lean disproof & exact characterization**:
  - `Papers.arxiv_2112_13290.unitCat_sugihara3_not_cocomplete` (witnessing failure of cocompleteness for `UnitCat Sugihara3`).
  - `Papers.arxiv_2112_13290.unitCat_isEnrichedCocomplete_iff_isIntegral` (proving `UnitCat V` is cocomplete if and only if `V` is integral).
- **Sharp repair**:
  - Under the additional hypothesis `MultiplicativeLattice.IsIntegral V`, `UnitCat V` is cocomplete and $\Omega$-completely distributive (`Papers.arxiv_2112_13290.isCompletelyDistributive_unitCat_of_isIntegral`).
  - Over an arbitrary commutative unital quantale `V` (without integrality), the terminal $\Omega$-category `TerminalCat V` ($\mathbb{1}_\top$, with hom-object $\top$) is always cocomplete and $\Omega$-completely distributive (`Papers.arxiv_2112_13290.terminalCat_isEnrichedCocomplete`, `Papers.arxiv_2112_13290.isCompletelyDistributive_terminalCat`).
