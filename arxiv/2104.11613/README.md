# A Formalised Theorem in the Partition Calculus (`arXiv:2104.11613v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Lawrence C. Paulson's
*A Formalised Theorem in the Partition Calculus*
(`theorem-partition.tex`).

## Source & Attribution

- **Title**: *A Formalised Theorem in the Partition Calculus*
- **Author(s)**: Lawrence C. Paulson
- **Copyright**: Copyright © 2021 Lawrence C. Paulson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11613 (`arXiv:2104.11613v2`, updated 2023-02-13); arXiv math.LO (2021); published in *Annals of Pure and Applied Logic* (2024), DOI: https://doi.org/10.1016/j.apal.2023.103246
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- **Shared Library (`PaperLib.SetTheory.Ordinal.PartitionCalculus`)**:
  - `Ordinal.PartitionArrow` and `Ordinal.PartitionArrow₂` on canonical `Ordinal.{u}` and `Ordinal.ToType`, plus well-order transport (`partitionArrow_iff_wellOrder`, `partitionArrow₂_iff_wellOrder`), monotonicity, symmetry, and Section 2 partition laws (`partitionArrow₂_omega0_omega0`, `not_partitionArrow₂_card_succ_omega0`, `partitionArrow₂_self_two`, `not_partitionArrow₂_self_three_of_not_isPrincipal_add`).
  - Order-type concatenation (`Ordinal.typeLT_union_of_forall_lt`), additively indecomposable tail extraction (`Ordinal.IsPrincipal.exists_subset_typeLT_eq_and_forall_lt`, Section 4.3), and strong-order-type decomposition (`Ordinal.exists_list_isPrincipal_add_orderType`, Section 4.2).
- **Paper Modules (`Papers.arxiv_2104_11613`)**:
  - `Papers/arxiv_2104_11613/Preliminaries.lean`: unordered pairs `unorderedPair`, monochromatic neighborhoods `monoNbr`, Hessenberg union bounds, Claim `(8)` (`claim8_zero_clique`), target index sets `monoTargetSet`, Claim `(9)` (`claim9_of_isPrincipal`, `claim9`), and Claim `(9')` (`claim9_singleton`).
  - `Papers/arxiv_2104_11613/FiniteCuts.lean`: finite segment decomposition (`beta_finite_cut_decomposition`, Equation (3)) and Claim `(10)` (`claim10_good_point_and_mono_map`).
  - `Papers/arxiv_2104_11613/InductiveConstruction.lean`: Section 5 corrigendum construction of a $1$-monochromatic set of order type at least $\omega\beta$ (`exists_monoOne_omega0_mul_of_no_zero_no_gamma`).
  - `Papers/arxiv_2104_11613/Theorem.lean`: `erdos_milner_aux` (Equation (2)), `erdos_milner` (Equation (1)), `erdos_omega0_opow_mul_nat` (Equation (4)), intended-domain joint non-vacuity witnesses, and sharpness checks.

## Source Mapping

| Source Location | Statement | Lean Declaration |
|:--- |:--- |:--- |
| Sec. 2 (ll. 91–95) | $\alpha \to (\beta_0, \dots, \beta_{k-1})^n$, $\alpha \to (\beta, \gamma)^2$ | `Papers.arxiv_2104_11613.PartitionArrow`, `Papers.arxiv_2104_11613.PartitionArrow₂` |
| Sec. 2 (l. 96) | $\omega \to (\omega, \omega)$ | `Papers.arxiv_2104_11613.partitionArrow₂_omega0_omega0` |
| Sec. 2 (l. 97) | $\alpha \not\to (\lvert\alpha\rvert + 1, \omega)$ | `Papers.arxiv_2104_11613.not_partitionArrow₂_card_succ_omega0` |
| Sec. 2 (l. 98) | $\alpha \to (\alpha, 2)$ | `Papers.arxiv_2104_11613.partitionArrow₂_self_two` |
| Sec. 2 (ll. 99–100) | $\neg \mathrm{IsPrincipal}\ (+)\ \alpha \implies \alpha \not\to (\alpha, 3)$ | `Papers.arxiv_2104_11613.not_partitionArrow₂_self_three_of_not_isPrincipal_add` |
| Sec. 4 / 5 (Equation (2), `Erdos_Milner_aux`) | $\alpha \to (k, \gamma)^2 \implies \alpha\beta \to (2k, \min(\gamma, \omega\beta))^2$ ($\alpha$ indecomp., $k > 1$, $\beta < \omega_1$) | `Papers.arxiv_2104_11613.erdos_milner_aux` |
| Sec. 4 (Equation (1), `Erdos_Milner`) | $\nu < \omega_1 \implies \omega^{1 + \nu n} \to (2^n, \omega^{1 + \nu})^2$ | `Papers.arxiv_2104_11613.erdos_milner` |
| Sec. 4.2 (`strong_ordertype_eq`) | Every well-ordered set is strong | `Papers.arxiv_2104_11613.strong_ordertype_eq` |
| Sec. 4.3 (`indecomposable_imp_Ex_less_sets`) | Tail extraction $\{x\} < A_2 \subseteq A_1$ | `Papers.arxiv_2104_11613.indecomposable_imp_Ex_less_sets` |
| Sec. 5 (8), (9), (9') | Neighborhood & index-set extraction lemmas | `claim8_zero_clique`, `claim9_of_isPrincipal`, `claim9`, `claim9_singleton` |
| Sec. 5 (Equation (3), Claim (10)) | Finite cuts & strictly monotone fixing map | `beta_finite_cut_decomposition`, `claim10_good_point_and_mono_map` |
| Sec. 5 (ll. 267–275, 332, 348–351) | Corrigendum construction of $Z$ with $\omega\beta \le \mathrm{tp}(Z)$ | `exists_monoOne_omega0_mul_of_no_zero_no_gamma` |
| Sec. 6 (Equation (4)) | $\omega^{n \cdot k} \to (\omega^n, k)^2$ | `Papers.arxiv_2104_11613.erdos_omega0_opow_mul_nat` |

## Formalization Notes

- **Section 2, lines 104–108 (Kunen 1971 quote)**: historical and motivational quotation concerning real-valued measurable cardinals, which is neither proved nor formalized in Paulson's paper and is therefore omitted here.
- **Section 4, lines 142–145 (general order-type disjunction)**: $\alpha\beta \to (2k, \gamma \vee \omega\beta)$ over arbitrary non-ordinal order types is discussed informally by Paulson as background motivation and immediately reformulated for ordinals as Equation (2) (`erdos_milner_aux`).
- **Section 5 (corrigendum construction)**: following Paulson's formalization, `InductiveConstruction.lean` implements the published Erdős–Milner corrigendum replacing claims (12)–(17) of the original 1959 paper.
