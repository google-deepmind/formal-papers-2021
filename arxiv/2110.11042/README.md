# A New Robust Network Slack Based Measure Model (`arXiv:2110.11042`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the deterministic and robust two-stage Slack-Based Measure (SBM) Data Envelopment Analysis (DEA) models from Alka Arya and Shubham Singh, *"A New Robust Network Slack Based Measure Model"* (`arXiv:2110.11042`, compiled source `template.tex`). All proofs compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using shared optimization infrastructure from `PaperLib.Optimization.*`.

## Source & Attribution

- **Title**: *A New Robust Network Slack Based Measure Model*
- **Author(s)**: Alka Arya, Shubham Singh
- **Copyright**: Copyright © 2021 Alka Arya, Shubham Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11042 (`arXiv:2110.11042v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers **every mathematical model, definition, equivalence theorem, and efficiency bound in Sections 2–3** of `template.tex`, strictly inside `namespace Papers.arxiv_2110_11042`:

- **Section 2 (Preliminaries)**: Tone's Table 1 fractional-to-LP SBM Charnes–Cooper equivalence and slack characterization (`§2.1`), SBM with undesirable outputs (`§2.2`), Portela directional ranges for negative data (`§2.3`), undesirable-free two-stage SBM (`§2.5`, `mod002`), and constraint-wise affine robust optimization (`§2.6`, `ar3` ↔ `ar4`) over ellipsoidal, polyhedral, and symmetric budgeted uncertainty sets.
- **Section 3.1 (Deterministic Two-Stage SBM)**: Stage 1 positive scaling (`mod1` ↔ `mod3` ↔ `mod4`), slack-inequality and ratio-variable equivalences (`mod02` ↔ `mod04` ↔ `mod004`), efficiency bounds (`Thm.effi1`), repaired Stage 2 equivalences (`05` ↔ `07` ↔ `09`), efficiency bounds (`Thm.effi2`), and overall series efficiency characterization.
- **Section 3.2 (Robust Two-Stage SBM)**: Uncertain two-stage models (`mod1.13` and robust Stage 2) and tractable counterpart equivalences + efficiency bounds under:
  - **Ellipsoidal uncertainty (`§3.2.1`)**: SOCP counterparts `mod1.14` (`Theorem1DEA`, `Thm.effi3`) and repaired `Secondstageellip` (`thm3`, `Thm.effi4`), plus zero-radius collapse to `mod004` and `09`.
  - **Polyhedral uncertainty (`§3.2.2`)**: LP counterparts `mod1.15` (`theoremR1`, `Thm.effi5`) and repaired `012` (`Thm.effi6`) under explicit polyhedron nonemptiness, dual nonnegativity, and per-constraint dual indexing.
  - **Symmetric budgeted uncertainty (`§3.2.3`)**: Bertsimas–Sim LP counterparts `mod1.015` (`Thm.effi7`) and `mod1.0015` (`Thm.effi8`), plus zero-budget collapse to `mod004` and `09`.
- **Non-Vacuity & Discrepancy Witnesses**: Every deterministic and robust model family is accompanied by a concrete non-degenerate `Fin 2` witness with strictly positive nominal data and nonzero deviations exhibiting both a frontier-efficient DMU (`Eff = 1`) and a strictly inefficient DMU (`Eff ∈ (0, 1)`), alongside formal counterexamples for every literal source statement discrepancy repaired in [Formalization Notes](#formalization-notes).
- **Non-theorem Sections**: Section 4 (*Case Study: Indian Banks*, `template.tex:899–1298`) is an empirical study computed with Lingo 11.0 (whose raw data table `tab:badata` is commented out and whose figures are omitted from the source archive) and Section 5 (*Conclusion*, `template.tex:1299–1320`) is prose commentary; neither contains mathematical theorems. Sections 2.4 (*Missing data*, prose discussion of `mice` imputation) and 4–5 therefore have no theorem targets.

## Module Architecture

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2110_11042.lean](Papers/arxiv_2110_11042/) | Top-level re-export umbrella | Imports all 7 paper modules |
| [Defs.lean](Papers/arxiv_2110_11042/Defs.lean) | SBM primitives, uncertainty sets, Stage 1/2 & robust model defs | `BasicSBMVar`, `basicSBMObj`, `undesirableSBMObj`, `portelaRangeX`, `ellipsoidalSet`, `polyhedralSet`, `symmBudgetSet`, `Stage1Point`, `Stage1EpigraphPoint`, `Stage2Point`, `Stage2EpigraphPoint`, `IsFeasibleMod1`..`IsFeasibleMod09`, `IsFeasibleMod113`, `IsFeasibleRobustStage2` |
| [DeterministicStage1.lean](Papers/arxiv_2110_11042/DeterministicStage1.lean) | Table 1 Charnes–Cooper, Stage 1 equivalence chain, `Thm.effi1`, `mod5` dual witness, `Fin 2` witness | `basicSBM_charnesCooperEquiv`, `isMinOn_basicSBMObj_iff_charnesCooper`, `isOptimalMod1_iff_isOptimalMod3`, `theorem_mod4_equiv`, `exists_mod5_unindexed_dual_mismatch`, `isOptimalMod1_iff_isOptimalMod004_lift`, `thm_effi1`, `stage1_fin2_witness` |
| [DeterministicStage2.lean](Papers/arxiv_2110_11042/DeterministicStage2.lean) | Undesirable SBM, `mod002`, literal Stage 2 errata, repaired `05 ↔ 07 ↔ 09`, `Thm.effi2`, `Fin 2` witness | `undesirableSBMObj_le_one_and_eq_one_iff_of_feasible`, `isOptimalMod002_iff_mod05_empty_undes`, `exists_stage2_literal_sign_breaks_mod05_mod07`, `exists_mod09_literal_unbounded`, `not_exists_isFeasibleMod09Literal`, `isOptimalMod05_iff_isOptimalMod07`, `isOptimalMod05_iff_isOptimalMod09`, `thm_effi2`, `overallEff_eq_one_iff`, `exists_stage2_fin2_eff_and_ineff` |
| [RobustDualityBridges.lean](Papers/arxiv_2110_11042/RobustDualityBridges.lean) | `ar3 ↔ ar4` bridge and ellipsoidal, polyhedral, and budgeted duality bridges | `forall_mem_affine_uncertainty_le_iff_supportFun`, `forall_mem_ellipsoidalSet_add_dotProduct_le_iff`, `forall_mem_polyhedralSet_add_dotProduct_le_iff`, `exists_polyhedral_unsound_without_nonneg`, `exists_polyhedral_empty_not_exists_dual`, `forall_mem_symmBudgetSet_add_dotProduct_le_iff`, `exists_symmBudget_oneSided_unsound` |
| [RobustEllipsoidal.lean](Papers/arxiv_2110_11042/RobustEllipsoidal.lean) | Ellipsoidal Stage 1 (`mod1.14`) and Stage 2 (`Secondstageellip`) SOCPs, `Thm.effi3`/`4`, zero-radius collapse, witness | `isFeasibleMod113_ellipsoidal_iff_mod114`, `theorem1DEA_mod114_optimal_iff`, `thm_effi3`, `isFeasibleRobustStage2_ellipsoidal_iff`, `thm3_secondStageEllip_optimal_iff`, `thm_effi4`, `secondStageEllip_literal_not_feasible`, `exists_secondStageEllip_literal_sign_unbounded`, `exists_nondegenerate_fin2_ellipsoidal_witness` |
| [RobustPolyhedral.lean](Papers/arxiv_2110_11042/RobustPolyhedral.lean) | Polyhedral Stage 1 (`mod1.15`) and Stage 2 (`012`) LPs, `Thm.effi5`/`6`, literal errata, witness | `isFeasibleMod113_polyhedral_iff_mod115`, `theoremR1_mod115_optimal_iff`, `thm_effi5`, `isFeasibleRobustStage2_polyhedral_iff_mod012`, `thm012_optimal_iff`, `thm_effi6`, `exists_mod115_literal_unsound_without_nonneg`, `exists_mod115_unindexed_duals_breaks_equiv`, `exists_mod115_empty_polyhedron_breaks_equiv`, `exists_mod012_spurious_omega_breaks_equiv`, `exists_nondegenerate_fin2_polyhedral_witness` |
| [RobustBudget.lean](Papers/arxiv_2110_11042/RobustBudget.lean) | Symmetric budgeted Stage 1 (`mod1.015`) and Stage 2 (`mod1.0015`) LPs, `Thm.effi7`/`8`, zero-budget collapse, witness | `isFeasibleMod113_symmBudget_iff_mod1015`, `mod1015_optimal_iff`, `thm_effi7`, `isFeasibleRobustStage2_symmBudget_iff_mod10015`, `mod10015_optimal_iff`, `thm_effi8`, `exists_mod1015_oneSided_unsound`, `exists_mod1015_missing_gamma_breaks_equiv`, `not_exists_isFeasibleMod10015Literal`, `exists_nondegenerate_fin2_budget_witness` |

## Shared Carriers Reused

- `PaperLib.Optimization.LinearFractional.Basic`: `Optimization.lfpObj`, `Optimization.lfpFeasible`, `Optimization.charnesCooperEquiv`, `Optimization.isMaxOn_lfpObj_iff_charnesCooper`
- `PaperLib.Optimization.RobustCounterpart.Basic`: `Optimization.RobustCounterpart.supportFun`, `Optimization.RobustCounterpart.transformedLpBall`, `Optimization.RobustCounterpart.supportFun_transformedLpBall_two`, `Optimization.RobustCounterpart.isCompact_transformedLpBall`
- `PaperLib.Optimization.LinearProgramming.RobustDuality`: `Matrix.matrixPolyhedron`, `Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff`, `Matrix.exists_forall_mem_matrixPolyhedron_not_exists_dual_of_empty`
- `PaperLib.Optimization.BudgetedUncertainty.Basic`: `Optimization.budgetPolytope`, `Optimization.IsBertsimasSimDualFeasible`, `Optimization.bertsimasSim_weak_duality`, `Optimization.exists_extremePoint_and_bertsimasSimDual_eq`

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2110_11042'`, and `lake exe axioms --module 'Papers.arxiv_2110_11042'`.

## Formalization Notes

Notes on local statement discrepancies between the literal compiled equations in `template.tex` (`arXiv:2110.11042`, Alka Arya & Shubham Singh) and their mathematically intended formulations. Every discrepancy below is accompanied by a formally verified counterexample and a sharp repaired theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2110_11042`.

### 1. Stage 1 Scaling Tuple and `mod4` Dual Argument (`template.tex:462, 475–498`)

- **Compiled source**: Line 462 writes the `mod1`-to-`mod3` scaling correspondence as $(S_{ik}^{-*}, S_{dk}, \lambda_j'^*)$ vs. $(t S_{ik}^{-*}, t S_{dk}, t \lambda_j'^*)$, omitting the scaling variable $p_1^*$. In the proof of Theorem `` (`template.tex:464–505`), dual models `` and `` sum the dual multipliers across $i$ and $d$ (`\sum_{i=1}^m u_{ik} + \theta/(m x_{ik}) \leq 0`) instead of maintaining per-constraint multipliers, and line 501 asserts $u_{ik}^* = 0$ in the dual comparison.
- **Counterexamples & Repairs**:
  - `Papers.arxiv_2110_11042.scaleStage1Point` scales all four components $(t p_1, t \lambda', t S^-, t S_d)$, yielding the exact optimality equivalence `Papers.arxiv_2110_11042.isOptimalMod1_iff_isOptimalMod3`.
  - `Papers.arxiv_2110_11042.exists_mod5_unindexed_dual_mismatch` constructs a concrete `m = 2, D = 1, n = 2` instance with strictly positive data where `` yields $1 \cdot \theta < F_k^1(s)$ against a `mod3`-feasible solution, breaking weak duality for the summed dual.
  - `Papers.arxiv_2110_11042.theorem_mod4_equiv` proves the primal equivalence `IsOptimalMod3 t x z k s ↔ IsOptimalMod4 t x z k s` directly (for $t > 0$ and $z_{dk} > 0$) by homogeneous scaling and cone-recession perturbation.

### 2. Stage 2 Undesirable-Output Objective Sign (`template.tex:438, 569, 577, 585, 689, 781, 861`)

- **Compiled source**: While Tone's undesirable-output SBM in §2.2 (`template.tex:217`) adds both desirable and undesirable slack ratios in the denominator, all compiled Stage 2 models (`mod2`, `05`, `07`, `09`, `Secondstageellip`, `012`, `mod1.0015`) print a minus sign (`- \sum_{r_2=1}^{s_2} S_{r_2 k}^+ / y_{r_2 k}^U` or `- \sum_{r_2=1}^{s_2} c_{r_2 k}`). This rewards increasing undesirable output excesses $S_{r_2 k}^+$, breaks equivalence between `05` and `07`, and leaves `c_{r_2 k}` unbounded below in the epigraph models (`c_{r_2 k} \to -\infty`, driving $w_k^2 \to +\infty$).
- **Counterexamples & Repairs**:
  - Literal sign breakdown and unboundedness are proved in `exists_stage2_literal_sign_breaks_mod05_mod07`, `exists_mod09_literal_unbounded`, `exists_secondStageEllip_literal_sign_unbounded`, `exists_mod012_literal_sign_unbounded`, and `exists_mod10015_literal_sign_unbounded`.
  - Repaired Stage 2 formulations (`stage2Obj`, `IsFeasibleMod05`, `IsFeasibleMod07`, `IsFeasibleMod09`, `IsFeasibleSecondStageEllip`, `IsFeasibleMod012`, `IsFeasibleMod10015`) restore the `+` sign on undesirable-output terms and verify exact equivalences (`isOptimalMod05_iff_isOptimalMod07`, `isOptimalMod05_iff_isOptimalMod09`, `thm3_secondStageEllip_optimal_iff`, `thm012_optimal_iff`, `mod10015_optimal_iff`).

### 3. Stage 2 Zero Intensity Equality `λ'_j = 0` and Missing Slack Nonnegativity (`template.tex:442, 571, 579, 589, 699, 789–790, 875`)

- **Compiled source**: Stage 2 epigraph models `09` (`template.tex:589`), `Secondstageellip` (`template.tex:699`), `012` (`template.tex:789`), and `mod1.0015` (`template.tex:875`) print `\lambda_j' = 0,\,\forall j` alongside `p_2 - \sum_{j=1}^n \lambda_j' = 0` and `p_2 > 0`, making every feasible set empty. In addition, `07` (`template.tex:579`) omits `S_{dk} \geq 0`, `05` (`template.tex:571`) prints `S_{ik}^- \geq 0` instead of `S_{dk} \geq 0` (while the prose variable list below `mod2` at `template.tex:442` introduces a stray `S_{i_2 k}^-`), and `mod1.0015` (`template.tex:875`) omits `\geq 0` after `S_{r_2 k}^+` (whereas `012` at `template.tex:790` groups `S_{r_2 k}^+` with the dual variables under a shared trailing `\geq 0`).
- **Counterexamples & Repairs**:
  - Unconditional infeasibility of `λ' = 0` is proved in `not_exists_isFeasibleMod09Literal` / `exists_mod09_literal_empty`, `secondStageEllip_literal_not_feasible` / `exists_secondStageEllip_literal_empty`, `not_exists_isFeasibleMod012Literal` / `exists_mod012_literal_empty`, and `not_exists_isFeasibleMod10015Literal` / `exists_mod10015_literal_empty`.
  - Breaking `05 ↔ 07` by omitting `0 ≤ sInt` in `07` is witnessed by `exists_mod07_without_sInt_nonneg_breaks_mod05`.
  - All repaired Stage 2 models enforce `0 ≤ s.lam j`, `0 ≤ s.sInt d`, `0 ≤ s.sDes r₁`, and `0 ≤ s.sUndes r₂`.

### 4. Polyhedral Robust Counterpart Nonnegativity, Nonemptiness, Indexing, and `Ω_d` (`template.tex:727–733, 778–790`)

- **Compiled source**:
  - In Stage 1 `mod1.15` (`template.tex:727–733`), the dual multipliers `\nu, \nu^1, \nu^2, \nu^3` lack nonnegativity constraints (`\geq 0`), `S_{ik}^- \geq 0` is omitted, dual vectors lack per-constraint indices `(i, d)`, nonemptiness of `Z_i` and `Z_d` is omitted, and line 730 prints `\forall i, \ell` instead of `\forall d, \ell` on the `z_{dj}^\ell` dual equality.
  - In Stage 2 `012` (`template.tex:778–790`), line 789 inserts a spurious radius factor `\Omega_d` in `z_{dk}^0 b_{dk} - S_{dk} + \sum_{k_1=1}^K q_d^{k_1} v_{k_1}^5 \Omega_d \leq 0`, dual vectors lack constraint indices `(d, r_1, r_2)`, polyhedron nonemptiness is omitted, and line 778 labels the linear optimization problem a "second-order conic optimization problem".
- **Counterexamples & Repairs**:
  - `exists_polyhedral_unsound_without_nonneg`, `exists_polyhedral_empty_not_exists_dual`, `exists_mod115_literal_unsound_without_nonneg`, `exists_mod115_missing_sMinus_nonneg_breaks_equiv`, `exists_mod115_unindexed_duals_breaks_equiv`, `exists_mod115_empty_polyhedron_breaks_equiv`, and `exists_mod012_spurious_omega_breaks_equiv` establish the necessity of each condition.
  - `theoremR1_mod115_optimal_iff` and `thm012_optimal_iff` prove exact polyhedral counterpart equivalence under explicit nonemptiness, dual nonnegativity, slack nonnegativity, and per-constraint dual indexing, without the spurious `\Omega_d`.

### 5. Symmetric Budgeted Dual Two-Sided Inequalities, `Γ` Multipliers, and Index Typos (`template.tex:829–834, 863–874`)

- **Compiled source**:
  - Over the symmetric budget polytope `\mathcal{U}_\Gamma = \{\zeta \in [-1, 1]^L \mid \|\zeta\|_1 \le \Gamma\}`, Bertsimas–Sim duality requires two-sided linear constraints `\pm c_\ell \le \kappa + \mu_\ell` (`|c_\ell| \le \kappa + \mu_\ell`). Both `mod1.015` (`template.tex:829–833`) and `mod1.0015` (`template.tex:863–873`) print only one-sided inequalities (`c_\ell \le \kappa + \mu_\ell`).
  - Lines 830 and 833 of `mod1.015` omit the budget parameters `\Gamma_d` and `\Gamma_i` before `\kappa^z` and `\kappa^x` in the `b_{dk}` and `a_{ik}` ratio constraints and drop constraint indices `(d, i)` on `\kappa, \mu`.
  - Line 872 of `mod1.0015` prints `\vartheta_{r_1}^2` instead of `\vartheta_{r_2}^2` and ends with `= 0` on an inequality; line 873 places `\sum_{\ell=1}^L \eta_{d\ell}^3` inside the pointwise `\forall d, \ell` inequality and also ends with `= 0`.
- **Counterexamples & Repairs**:
  - `exists_symmBudget_oneSided_unsound`, `exists_mod1015_oneSided_unsound`, and `exists_mod1015_missing_gamma_breaks_equiv` show that one-sided dual bounds break soundness and omitting `\Gamma` breaks zero-budget collapse.
  - `mod1015_optimal_iff` and `mod10015_optimal_iff` prove exact budgeted counterpart equivalences with two-sided dual constraints, per-constraint duals, and restored `\Gamma` multipliers.

### 6. Overall Efficiency Condition and Index Typos (`template.tex:596, 709, 799, 885`)

- **Compiled source**: The overall efficiency characterizations at lines 596, 709, 799, and 885 read `E_k^{O*} = 1, i.e. iff E_k^{2*} = 1 and E_k^{2*} = 1` (repeating Stage 2 efficiency twice; line 799 also prints "ellipsoidal perturbation" in the polyhedral section).
- **Repairs**: `overallEff_eq_one_iff`, `ellipsoidal_overallEff_eq_one_iff`, `polyhedral_overallEff_eq_one_iff`, and `budget_overallEff_eq_one_iff` prove `overallEff e1 e2 = 1 ↔ e1 = 1 ∧ e2 = 1` for `e1, e2 ∈ (0, 1]`.
